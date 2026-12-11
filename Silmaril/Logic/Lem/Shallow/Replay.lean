module

public import Silmaril.Logic.Lem.Shallow.Notation
public import Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
public meta import Lean.Elab.Command
public meta import Silmaril.Logic.Lem.Surface.Lexer.Defs

/-! # Compositional kernel checks for large literal Lem files

The command proposes a parse, tokens and cut points. At each cut,
conversion checks an equation between two states of the same scanner
or parser, with arbitrary residual fuel and accumulator. The last
equation checks the actual end of the file. There is no second grammar.
-/

namespace Silmaril.Logic.Lem.Shallow
open Surface Surface.Lexer

meta section
deriving instance Lean.ToExpr for Kind
deriving instance Lean.ToExpr for Gap
deriving instance Lean.ToExpr for Token
end

scoped elab "lem_tokens% " f:str s:str : term => do
  match Lexer.tokenize f.getString s.getString with
  | .error _ => throwError "lexer failure"
  | .ok ts =>
    return Lean.mkApp2 (Lean.mkConst ``List.toArray [Lean.Level.zero])
      (Lean.mkConst ``Token) (Lean.toExpr ts.toList)

-- Nearby reads share the reduction of a block of 512 and a sub-block of 16.
private def readAt (ts : Array Lexer.Token) (i : Nat) : Option Lexer.Token :=
  let block := ts.toList.drop (512 * (i / 512))
  (block.drop (16 * (i % 512 / 16)))[i % 512 % 16]?

private theorem read_eq (ts : Array Lexer.Token) (i : Nat) : ts[i]? = readAt ts i := by
  simp only [readAt, List.getElem?_drop, Nat.div_add_mod, Array.getElem?_toList]

open Lean Elab Tactic in
local elab "expand_pattern_read" indices:(" with_indices")? : tactic => do
  let deps := patternDeps indices.isSome (← getEnv) ``Surface.parseFileNamed {}
  let goal ← getMainGoal
  let type ← Meta.deltaExpand (← goal.getType) (fun n => deps.getD n false)
  replaceMainGoal [← goal.replaceTargetDefEq type]

private structure Mark where
  pos : Position
  tail : List Char

private def run (p : Mark) (acc : Array Token) (n : Nat) :=
  scan p.pos .adjacent acc n p.tail

private def part (ts : List Token) (a b : Mark) (spent : Nat) :=
  ∀ n acc, run a acc (n + spent) = run b (ts.foldl Array.push acc) n

private def partCheck (ts : List Token) (a b : Mark) (spent : Nat) :
    {q : Prop // q ↔ part ts a b spent} :=
  ⟨_, by unfold part run; expand_pattern_read; simp only [String.contains_char_eq]; rfl⟩

private def last (ts : List Token) (p : Mark) (fuel : Nat) : Prop :=
  ∀ acc, run p acc fuel = .ok (ts.foldl Array.push acc)

private def lastCheck (ts : List Token) (p : Mark) (fuel : Nat) :
    {q : Prop // q ↔ last ts p fuel} :=
  ⟨_, by unfold last run; expand_pattern_read; simp only [String.contains_char_eq]; rfl⟩

private theorem prepend {ts us a b f g} (h : part ts a b f) (k : last us b g) :
    last (ts ++ us) a (g + f) := by
  intro acc; rw [h, k, List.foldl_append]

private theorem prependDrop {ts : List Token} {a b f g i k}
    (h : part ((ts.drop i).take k) a b f) (l : last (ts.drop (i + k)) b g) :
    last (ts.drop i) a (g + f) := by
  rw [← List.drop_drop] at l
  simpa only [List.take_append_drop] using prepend h l

private theorem complete {file text : String} {ts : Array Token} {fuel}
    {cs : List Char} (h : last ts.toList ⟨{file}, cs⟩ fuel)
    (chars : text.toList = cs) (eq : text.utf8ByteSize = fuel) :
    tokenize file text = .ok ts := by
  have e := h #[]; rw [List.foldl_push_eq_append'] at e; simpa [tokenize, run, eq, chars] using e

open Surface.Parser

-- These are the two arguments of the outer someItems. assemble checks
-- the decomposition by conversion against Parser.declarations.
private def item (k : Nat) : P Decl := do
  let d ← declaration (declarations k)
  let _ ← accept ";;"
  return d

private def more : P Bool := do return !((← peek) matches .eof | .sym "end")

-- A chunk checks the actual shared loop with an opaque residual fuel/accumulator.
private def loop (ts : Array Token) (acc : List Decl) (n start : Nat) :=
  manyLoop more (item (ts.size - 1)) acc n { tokens := ts, index := start }

private def chunk (ts : Array Token) (ds : List Decl) (i j : Nat) : Prop :=
  ∀ (n : Nat) (acc : List Decl),
    loop ts acc (n + ds.length) i = loop ts (ds.reverse ++ acc) n j

private def chunkCheck (ts : Array Token) (ds : List Decl) (i j : Nat) :
    {q : Prop // q ↔ chunk ts ds i j} :=
  ⟨_, by
    unfold chunk loop item
    expand_pattern_read with_indices; simp only [startsWith_eq, endsWith_eq, read_eq]; rfl⟩

private theorem join {ts ds es i j k} (f : chunk ts ds i j) (g : chunk ts es j k) :
    chunk ts (ds ++ es) i k := by
  intro n acc
  rw [List.length_append, Nat.add_comm ds.length, ← Nat.add_assoc, f, g,
    List.reverse_append, List.append_assoc]

private def firstCheck (ts : Array Token) (d : Decl) (i : Nat) :
    {q : Prop // q ↔ item (ts.size - 1) { tokens := ts } = .ok (d, ⟨ts, i⟩)} :=
  ⟨_, by unfold item; expand_pattern_read with_indices; simp only [startsWith_eq, endsWith_eq, read_eq]; rfl⟩

private theorem finishLoop {ts ds i j} (c : chunk ts ds i j)
    (enough : ds.length < ts.size - i)
    (stop : peek ⟨ts, j⟩ = .ok (.eof, ⟨ts, j⟩)) :
    loop ts [] (ts.size - i) i = .ok (ds, ⟨ts, j⟩) := by
  have fuel : ts.size - i = ((ts.size - i - ds.length - 1) + 1) + ds.length := by omega
  rw [fuel, c, List.append_nil]
  simp [loop, manyLoop, more, Bind.bind, StateT.bind, Pure.pure, StateT.pure, stop, Except.bind, Except.pure]

private theorem assemble {ts : Array Token} {d ds i j}
    (first : (firstCheck ts d i).val) (rest : chunk ts ds i j)
    (enough : ds.length < ts.size - i) (stop : peek ⟨ts, j⟩ = .ok (.eof, ⟨ts, j⟩)) :
    Parser.file.run { tokens := ts } = .ok (d :: ds, ⟨ts, j⟩) := by
  have head := (firstCheck ts d i).property.mp first
  have tail := finishLoop rest enough stop
  have decl : declarations ts.size { tokens := ts } = .ok (d :: ds, ⟨ts, j⟩) := by
    rw [show ts.size = (ts.size - 1) + 1 by omega]
    change someItems more (item (ts.size - 1)) _ = _
    unfold loop at tail
    simp [someItems, many, remaining, get, getThe, MonadStateOf.get, StateT.get,
      Bind.bind, StateT.bind, Pure.pure, StateT.pure, Except.bind, Except.pure, head, tail]
  simp [Parser.file, StateT.run, remaining, get, getThe, MonadStateOf.get, StateT.get,
    Bind.bind, StateT.bind, Pure.pure, StateT.pure, Except.bind, Except.pure, decl, stop]
  rfl

private theorem joinDrop {ts} {ds : List Decl} {a b c i k}
    (h : chunk ts ((ds.drop i).take k) a b) (l : chunk ts (ds.drop (i + k)) b c) :
    chunk ts (ds.drop i) a c := by
  rw [← List.drop_drop] at l
  simpa only [List.take_append_drop] using join h l

private theorem emptyChunk {ts ds a} (e : ds = []) : chunk ts ds a a := by
  subst ds; intro n acc; rfl

open Surface Surface.Lexer Lean Elab Command

meta section
private def identFor (x : Ident) (tag : String) := mkIdent (x.getId.str tag)

/-- Propose cut points by stopping the real scanner just after a token.
The diagnostic is a hint only. The kernel independently checks each cut. -/
private def lexCuts (file text : String) (tokens : Array Lexer.Token) :
    Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  let mut chars := text.toList
  let mut pos := {file : Surface.Position}
  let mut lo := 0
  let mut fuel := 192
  for _ in [:text.utf8ByteSize] do
    match scan pos .adjacent #[] fuel chars with
    | .ok _ => break
    | .error e =>
      let stop := e.span.start.offset
      let some j := tokens.findIdx? (fun t => t.span.stop.offset == stop)
        | fuel := fuel + 1; continue
      if j < i || e.message != "lexer input budget exhausted" then
        fuel := fuel + 1; continue
      let p := tokens[j]!.span.stop
      let n := ((text.toUTF8.extract 0 stop |> String.fromUTF8!).length)
      out := out.push (j + 1, n, fuel)
      chars := chars.drop (n - lo)
      lo := n
      pos := p
      i := j + 1
      fuel := 192
  return out

private def lexProof (x ts text : Ident) (file src : String) (tokens : Array Lexer.Token) :
    CommandElabM Ident := do
  let fn := quote file
  let blocks := lexCuts file src tokens
  let chars := src.toList.toArray
  let mut hi := chars.size
  let mut rest ← `([])
  for (_, idx, _) in (#[ (0,0,0) ] ++ blocks).reverse do
    let id := identFor x s!"chars{idx}"
    let chunk := String.ofList (chars.extract idx hi).toList
    elabCommand (← `(private def $id : List Char := ($(quote chunk) : String).toList ++ $rest))
    rest ← `($id:ident)
    hi := idx
  let mut a ← `(⟨{file := $fn}, $rest⟩)
  let mut acc := []
  let mut i := 0
  let mut fuel := src.utf8ByteSize
  for (j, off, used) in blocks do
    let p := tokens[j - 1]!.span.stop
    let tail := identFor x s!"chars{off}"
    let b ← `(⟨⟨$(quote p.file), $(quote p.offset), $(quote p.line), $(quote p.column)⟩, $tail:ident⟩)
    let id := identFor x s!"lex{i}"
    elabCommand (← `(private theorem $id : part
      ((($ts).toList.drop $(quote i)).take $(quote (j - i))) $a $b $(quote used) := by
        apply (partCheck _ _ _ _).property.mp
        intro n acc; lem_rfl))
    acc := id :: acc
    i := j
    a := b
    fuel := fuel - used
  let tail := identFor x "tail"
  elabCommand (← `(private theorem $tail : last (($ts).toList.drop $(quote i)) $a $(quote fuel) := by
    apply (lastCheck _ _ _).property.mp
    intro acc; lem_rfl))
  let mut prf ← `($tail:ident)
  for c in acc do prf ← `(prependDrop $c $prf)
  let lex := identFor x "lex"
  elabCommand (← `(private theorem $lex : Lexer.tokenize $fn $text = .ok $ts := by
    have h := $prf
    exact complete (ts := $ts) h (by lem_rfl) (by lem_rfl)))
  return lex

private def parserProof (x ts ast lex : Ident) (f src : StrLit)
    (tokens : Array Lexer.Token) (ds : List Decl) : CommandElabM Ident := do
  let js := ds.toArray.map fun d =>
    (tokens.findIdx? (fun t => t.span.start.offset == d.span.start.offset)).getD 0
  let stops := js.push (tokens.size - 1)
  let mut i := 1
  let mut cuts := []
  for j in [2:stops.size] do
    if j == js.size || stops[j + 1]! - stops[i]! > 128 then
      let id := identFor x s!"decl{i}"
      elabCommand (← `(private theorem $id : chunk $ts
        ((($ast).decls.drop $(quote i)).take $(quote (j - i))) $(quote stops[i]!) $(quote stops[j]!) := by
          apply (chunkCheck _ _ _ _).property.mp
          intro n acc; lem_rfl))
      cuts := id :: cuts
      i := j
  let start := quote stops[1]!
  let stop := quote stops[js.size]!
  let final := identFor x "final"
  elabCommand (← `(private theorem $final : chunk $ts (($ast).decls.drop $(quote js.size)) $stop $stop :=
    emptyChunk (by lem_rfl)))
  let mut prf ← `($final:ident)
  for c in cuts do prf ← `(joinDrop $c $prf)
  let result := identFor x "result"
  elabCommand (← `(private theorem $result : Surface.Parser.file.run {tokens := $ts} =
      .ok (($ast).decls, ⟨$ts, $stop⟩) := by
    have h := $prf
    exact assemble (d := ($ast).decls[0]'(by decide +kernel)) (i := $start)
      (by lem_rfl) h (by decide +kernel) (by lem_rfl)))
  let parse := identFor x "parse"
  elabCommand (← `(theorem $parse : Surface.parseFileNamed $f $src = .ok $ast := by
    have e : Lexer.tokenize $f $src = .ok $ts := $lex
    unfold Surface.parseFileNamed
    simp only [e, bind, Except.bind, ($result:ident)]
    lem_rfl))
  return parse
end

public section
/-- Export the located tokens and their exact scanner equation as `name.checked`.
They can be shared by the ordinary parser and clients of the numbered grammar. -/
scoped elab "lem_scan " x:ident f:str " => " src:str : command => do
  let .ok tokens := Lexer.tokenize f.getString src.getString | throwError "invalid tokens"
  elabCommand (← `(def $x := lem_tokens% $f $src))
  let text := identFor x "text"
  elabCommand (← `(private def $text := $src))
  let lex ← lexProof x x text f.getString src.getString tokens
  let proof := identFor x "checked"
  elabCommand (← `(theorem $proof : Lexer.tokenize $f $src = .ok $x := $lex))

/-- Define a singleton Parsed batch and its exact AST and parse theorem.
Optionally check an independently quoted candidate. For large files, use
set_option Elab.async false to check one block at a time. -/
private meta def stage (x : Ident) (f src : StrLit) (candidate scanned : Option Ident) : CommandElabM Unit := do
  let .ok tokens := Lexer.tokenize f.getString src.getString | throwError "invalid tokens"
  let file ← match Surface.parseFileNamed f.getString src.getString with
    | .ok a => pure a
    | .error e => throwError "{toString e}"
  let ast := candidate.getD (identFor x "ast")
  if candidate.isNone then elabCommand (← `(def $ast := lem_ast% $f $src))
  let ts := scanned.getD (identFor x "tokens")
  let lex ← if scanned.isSome then pure (identFor ts "checked") else do
    let text := identFor x "text"
    elabCommand (← `(private def $ts := lem_tokens% $f $src))
    elabCommand (← `(private def $text := $src))
    lexProof x ts text f.getString src.getString tokens
  let parse ← parserProof x ts ast lex f src tokens file.decls
  elabCommand (← `(def $x := Parsed.cons $f $src $ast $parse Parsed.empty))

scoped syntax "lem_file " ident str " => " str (" using " ident)? (" scanned_by " ident)? : command

elab_rules : command
  | `(lem_file $x:ident $f:str => $src:str $[using $ast:ident]? $[scanned_by $ts:ident]?) =>
    stage x f src ast ts
end
end Silmaril.Logic.Lem.Shallow
