module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The control lane

`type_block_construct` and `type_branch` of `src/lib-wax/typing.ml`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This lane covers `do` blocks,
`loop`, `if`, `while`, `br`, `br_if` (with or without values), `return`,
`unreachable` and `?:`.

* Omitted block results are inferred by joining the reachable fall-through with the
  values of branches to the label.
* After a branch, `return` or `unreachable` the stack is polymorphic, and the
  end-of-block check is skipped.
* Block parameters need stack holes, and are reported. `br_if` with values delivers all
  but the last value (its condition) and leaves them on the stack when not taken.
* `br_table` is typed as upstream types it; `dispatch` and `match` are typed and lowered
  as the blocks they stand for (`lower_dispatch`, `lower_match`), with `match`'s labels
  chosen as `fresh_match_labels` chooses them.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Control

open Elab

/-- A block's result cells: its declared results, or, with omitted results in check
position, the expected type (`check_instruction` fills them in from the context). -/
def declaredResults (loc : Loc) (typ : FuncType) (expected : Option IValType) : ElabM (List Cell) :=
  match typ.results, expected with
  | [], some e => do return [← fresh (.valtype e)]
  | rs, _ => rs.mapM fun r => do fresh (.valtype (← resolveValType loc r))

/-- The single result type a block body's trailing value is checked against. -/
def singleResult (declared : List Cell) : ElabM (Option IValType) := do
  match declared with
  | [c] => match ← getT c with
    | .valtype t => return some t
    | _ => return none
  | _ => return none

/-- A nested block construct without parameters (`do`, `loop`, `if`, `try_table`, legacy
`try`, structured `try`): what `classify_trailing` calls self-resolving among blocks. A
parameterized one is a statement, never checked against a result. -/
def nestedBlock : InstrDesc Loc → Bool
  | .block _ typ _ | .loop _ typ _ | .if_ _ typ .. | .tryTable _ typ .. | .try_ _ typ ..
  | .tryCatch _ typ .. => typ.params.isEmpty
  | _ => false

/-- The type a block body's trailing statement is checked against. A block in check
position (`expected`, `block_keep_bool`) checks a trailing construction or leaf against its
result, but lets a trailing nested block (`nestedBlock`) synthesize its own type, which
the block's end then checks. A synthesized block's values have their natural types
(`resolveOmitted`, as a binding settles them), so `do f32 { do { 1; } }` in check position
is rejected, as upstream rejects it. Elsewhere (a function body, a block in synthesis position) the
trailing statement is checked against the single result. -/
def trailingResult (declared : List Cell) (expected : Option IValType)
    (body : List (Instr Loc)) : ElabM (Option IValType) :=
  if synthTrailing expected body then pure none else singleResult declared
where
  /-- Whether the trailing statement is a nested block left to synthesize. -/
  synthTrailing (expected : Option IValType) (body : List (Instr Loc)) : Bool :=
    expected.isSome && (body.getLast?.map (nestedBlock ·.desc)).getD false

/-- A trailing nested block (`nestedBlock`) that synthesized has its values at their natural
types (`resolveOmitted`, as a binding settles them): the result cells of the last typed
statement, and only those (`seqWith` types one statement per entry, and a block without
parameters takes nothing off the frame). -/
def settleTrailingNested (loc : Loc) (body : List (Instr Loc)) (out : List TypedInstr) :
    ElabM Unit := do
  if (body.getLast?.map (nestedBlock ·.desc)).getD false then
    for c in (out.getLast?.map (·.info.cells)).getD #[] do
      let _ ← resolveOmitted loc c

/-- A branch value (`br`, `br_if`, `br_table`) is synthesized: upstream types it on its own
and checks it against the label's types afterwards, even in a block in check position. A
nested block there (`nestedBlock`) infers its type at its values' natural types, so its
result cells are settled before the values are delivered. The operand `(v₁, …)` of several
values is a sequence: each element is considered. With `cond`, the operand's last cell is
`br_if`'s condition or `br_table`'s index, not a branch value, and is left as it is (it is
checked against `i32`, where an integer literal's natural type is the same). -/
def settleOperand (loc : Loc) (i : Instr Loc) (r : TypedInstr) (cond : Bool := false) :
    ElabM Unit := do
  let pairs : List (Instr Loc × TypedInstr) := match i.desc, r.desc with
    | .sequence is, .sequence rs => is.zip rs
    | _, _ => [(i, r)]
  -- Each cell of the operand, in order, with whether it comes from a nested block.
  let cells : List (Cell × Bool) := pairs.flatMap fun (a, b) =>
    b.info.cells.toList.map fun c => (c, nestedBlock a.desc)
  let values := if cond then cells.dropLast else cells
  for (c, nested) in values do
    if nested then
      let _ ← resolveOmitted loc c

/-- A `do` block or `loop`: declared results are checked; omitted ones are inferred by
joining the reachable fall-through and the branches to a block's label. A branch to a
loop's label continues the loop and carries no values. In check position (`expected`),
omitted results are `expected`, and a trailing nested block synthesizes
(`trailingResult`); with inferred results it synthesizes too (`settleTrailingNested`). -/
def elabBlock (h : Hooks) (l : Option Label) (typ : FuncType) (isLoop : Bool) (body : List (Instr Loc))
    (expected : Option IValType := none) :
    ElabM (List TypedInstr × Array Cell) := do
  let loc := (l.map (·.loc)).getD ⟨0, 0⟩
  let entry ← takeArgs h loc typ
  let declared ← declaredResults loc typ expected
  -- A branch to a loop's label carries its parameters.
  let targets : Option (Array Cell) :=
    if isLoop then some entry else if declared.isEmpty then none else some declared.toArray
  modify fun s => { s with labels := ⟨l.map (·.desc), targets, [], false⟩ :: s.labels }
  let (body', stack, reach) ← h.elabSeqFrom entry (← trailingResult declared expected body) body
  -- A trailing nested block that synthesized has its values at their natural types: in
  -- check position (`trailingResult`), and when the results are inferred, as upstream
  -- synthesizes a trailing statement against an inferring result (`block_contents`).
  if expected.isSome || (typ.params.isEmpty && declared.isEmpty) then
    settleTrailingNested loc body body'
  let info ← match (← get).labels with
    | i :: _ => pure i
    | [] => fail loc "label stack underflow"
  -- After a block: its end is reached by falling through or by a branch to its label.
  -- After a loop: only by falling through (a branch to a loop's label continues it).
  let reachOut := reach || (!isLoop && info.taken)
  modify fun s => { s with labels := s.labels.tail, reachable := reachOut }
  if declared.isEmpty then
    let exits := endExits reach stack ++ (if isLoop then [] else info.collected)
    return (body', ← joinExits h loc exits)
  else
    checkEnd h loc reach stack declared.toArray
    return (body', declared.toArray)


/-- `Ast_utils.lower_dispatch`: the nested-block switch a `dispatch` stands for. The
first arm's block is innermost and holds the `br_table`; each block is followed by the
body of the arm it names, so an arm falls through into the next. -/
def lowerDispatch (loc : Loc) (index : Instr Loc) (cases : List Label) (default : Label)
    (arms : List (Ident × Located (List (Instr Loc)))) : List (Instr Loc) :=
  let mk (d : InstrDesc Loc) : Instr Loc := .mk d loc {}
  let void : FuncType := ⟨[], []⟩
  let br := mk (.brTable (cases ++ [default]) index)
  let rec build : List (Ident × Located (List (Instr Loc))) → Instr Loc
    | [(c, _)] => mk (.block (some c) void ⟨[br], loc⟩)
    | (c, _) :: rest@((_, next) :: _) => mk (.block (some c) void ⟨build rest :: next.desc, loc⟩)
    | [] => br
  match arms.reverse with
  | [] => [br]
  | rev@((_, outer) :: _) => build rev :: outer.desc

/-- `Ast_utils.lower_match`: the type-test ladder a `match` stands for. The scrutinee is
threaded through a `br_on_cast`/`br_on_null` chain, first test innermost, each branching
to its arm's block; the last fall-through is dropped and escapes to the default. Each
arm's block is followed by the arm's body, its value bound (`p: &t =>`) or dropped
(`&t =>`). `labels` gives one label per arm, then the escape label. -/
def lowerMatch (loc : Loc) (labels : List Label) (scrutinee : Instr Loc)
    (arms : List (MatchPattern × Located (List (Instr Loc)))) (default : List (Instr Loc)) :
    List (Instr Loc) :=
  let mk (d : InstrDesc Loc) : Instr Loc := .mk d loc {}
  let void : FuncType := ⟨[], []⟩
  let res : MatchPattern → FuncType
    | .matchCast _ rt => ⟨[], [.ref rt]⟩
    | .matchNull => void
  let consume (blk : Instr Loc) (pat : MatchPattern) (body : List (Instr Loc)) : List (Instr Loc) :=
    match pat with
    | .matchCast (some b) rt => mk (.let_ [(some b, some (.ref rt))] (some blk)) :: body
    | .matchCast none _ => mk (.let_ [(none, none)] (some blk)) :: body
    | .matchNull => blk :: body
  match arms, labels.dropLast, labels.getLast? with
  | (p0, b0) :: restArms, l0 :: restLabels, some escape =>
    let chain := (labels.dropLast.zip arms).foldl (fun operand (lbl, pat, _) =>
      match pat with
      | .matchCast _ rt => mk (.brOnCast lbl rt operand)
      | .matchNull => mk (.brOnNull lbl operand)) scrutinee
    let inner := [mk (.let_ [(none, none)] (some chain)), mk (.br escape none)]
    let blockL0 := mk (.block (some l0) (res p0) ⟨inner, loc⟩)
    let rec wrap (prev : Instr Loc) (prevPat : MatchPattern) (prevBody : List (Instr Loc)) :
        List Label → List (MatchPattern × Located (List (Instr Loc))) → List (Instr Loc)
      | lbl :: ls, (pat, body) :: as =>
        wrap (mk (.block (some lbl) (res pat) ⟨consume prev prevPat prevBody, loc⟩)) pat body.desc ls as
      | _, _ => mk (.block (some escape) void ⟨consume prev prevPat prevBody, loc⟩) :: default
    wrap blockL0 p0 b0.desc restLabels restArms
  | _, _, _ => default

/-- Upstream checks the ladder with refined fall-through types, then rebuilds the
`match`. Its [second lowering](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L1969-L2004)
uses the recovered scrutinee as the source of every generated cast.
For each later cast, `GC.castOperand` has put a singleton sequence around
the preceding test. Change only the source carried by this sequence. The
test keeps its refined result and the first operand is never traversed. -/
def matchCastSources (refs : RefOps) (pats : List MatchPattern) (outer : TypedInstr) : ElabM TypedInstr := do
  let malformed {α} : ElabM α := fail outer.info.loc "unexpected lowered match shape"
  let rec chain : Nat → TypedInstr → ElabM (TypedInstr × Cell)
    | 1, first => do
      let v ← match first.desc with
        | .brOnNull _ v | .brOnCast _ _ v => pure v
        | _ => malformed
      let c ← one v
      refs.matchCasts outer.info.loc c pats
      return (first, c)
    | n+2, .mk (.brOnNull l v) a h => do
      let (v', c) ← chain (n+1) v
      return (.mk (.brOnNull l v') a h, c)
    | n+2, .mk (.brOnCast l rt (.mk (.sequence [v]) source hints)) a h => do
      let (v', c) ← chain (n+1) v
      let operand := Instr.mk (.sequence [v']) { source with cells := #[c] } hints
      return (.mk (.brOnCast l rt operand) a h, c)
    | _, _ => malformed
  let rec blocks (n : Nat) (blk : TypedInstr) : ElabM TypedInstr := do
    let .block l ty body := blk.desc | malformed
    let first :: rest := body.desc | malformed
    let first' ← match n, first.desc with
      | 0, .let_ p (some v) => do
        let (v', _) ← chain pats.length v
        pure (.mk (.let_ p (some v')) first.info first.hints)
      | k+1, .let_ p (some v) => do
        pure (.mk (.let_ p (some (← blocks k v))) first.info first.hints)
      | k+1, .block .. => blocks k first
      | _, _ => malformed
    return .mk (.block l ty { body with desc := first' :: rest }) blk.info blk.hints
  blocks pats.length outer

/-- The labels a statement list defines (`labels_in_list`). -/
partial def labelsOf (is : List (Instr Loc)) : List String :=
  is.flatMap fun i =>
    let own (l : Option Label) := (l.map (·.desc)).toList
    match i.desc with
    | .block l _ b | .loop l _ b => own l ++ labelsOf b.desc
    | .if_ l _ _ t e => own l ++ labelsOf t.desc ++ ((e.map (labelsOf ·.desc)).getD [])
    | .while_ l _ _ b => own l ++ labelsOf b.desc
    | .tryTable l _ _ b | .try_ l _ b _ _ | .tryCatch l _ b _ => own l ++ labelsOf b.desc
    | .dispatch _ _ _ arms => arms.flatMap fun (a, b) => a.desc :: labelsOf b.desc
    | .match_ _ arms d => arms.flatMap (labelsOf ·.2.desc) ++ labelsOf d.desc
    | _ => []

/-- `fresh_match_labels`: `arm`, `arm_1`, … then `default`, each bumped (`arm1`, …)
past the labels in use. -/
def freshMatchLabels (used : List String) (n : Nat) : List String := Id.run do
  let fresh (used : List String) (base : String) : String := Id.run do
    let mut i := 0
    let mut name := base
    while used.contains name do
      i := i + 1
      name := base ++ toString i
    return name
  let mut used := used
  let mut out := []
  for i in [0:n] do
    let name := fresh used (if i == 0 then "arm" else s!"arm_{i}")
    used := name :: used
    out := out ++ [name]
  return out ++ [fresh used "default"]

/-- A `dispatch` or `match` (`i`), typed as its lowering (`lower_dispatch`, `lower_match`).
* **In statement position** (`State.inlineEntry`, set by `seqWith`), upstream types the
  lowering as a sequence in the current stack (`toplevel_instruction`). It starts from the
  values the statements before it left, which its statement took (`statementArgs`), so the
  trailing arm's holes can take them. Whatever is on the stack at its end, those values
  included, stays there for the statements that follow, as the instruction's values. A
  divergence in the trailing arm leaves the frame unreachable (`stackAfter`). The last
  written dispatch arm or the match default binds and initializes locals in the enclosing
  scope. Earlier arms are inside generated blocks, each with its own scope.
* **Anywhere else** (an operand), upstream checks the lowering in isolation, as a void
  block body: a value left at a reachable end is an error. -/
def inlineBody (h : Hooks) (i : Instr Loc) (lowered : List (Instr Loc)) :
    ElabM (Option TypedInstr) := do
  let st ← get
  let stmt := st.inlineEntry
  let entry : SeqEntry := if stmt then { stack := st.blockArgs, inlineScope := true } else {}
  modify fun s => { s with inlineEntry := false, blockArgs := if stmt then #[] else s.blockArgs }
  let (body', stack, reach) ← h.elabSeqFrom entry none lowered
  if !stmt && reach && !stack.isEmpty then fail i.info "This value remains on the stack."
  let body' ← match i.desc, body' with
    | .match_ _ arms _, outer :: rest =>
      -- The first test already uses the scrutinee, including a first cast's widening.
      if (arms.drop 1).any (fun arm => arm.1 matches .matchCast ..) then do
        pure ((← matchCastSources h.refs (arms.map (·.1)) outer) :: rest)
      else pure body'
    | _, _ => pure body'
  modify fun s => { s with reachable := reach }
  return some <| .mk (.sequence body') (annot (if stmt then stack else #[]) i.info) i.hints

/-- The lane; with `expected`, its check mode for blocks with omitted results. -/
def elabLane (h : Hooks) (i : Instr Loc) (expected : Option IValType := none) :
    ElabM (Option TypedInstr) := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  match i.desc with
  | .unreachable => do markUnreachable; return some <| mk .unreachable #[]
  | .return_ v => do
    let v' ← v.mapM h.elabInstr
    let vals := (v'.map (·.info.cells)).getD #[]
    checkValues h loc vals (← get).returns
    markUnreachable
    return some <| mk (.return_ v') #[]
  | .br l v => do
    let v' ← v.mapM h.elabInstr
    if let (some v, some v') := (v, v') then settleOperand loc v v'
    deliver h loc l ((v'.map (·.info.cells)).getD #[])
    markUnreachable
    return some <| mk (.br l v') #[]
  | .brIf l c => do
    -- `br_if 'l (v₁, …, cond)`: the last value is the condition; the others are
    -- delivered to the label and, when the branch is not taken, stay on the stack.
    let c' ← h.elabInstr c
    settleOperand loc c c' (cond := true)
    let cells := c'.info.cells
    let some cond := cells.back? | fail c.info "br_if needs a condition"
    checkWith h c.info cond i32
    let vals := cells.pop
    deliver h loc l vals
    return some <| mk (.brIf l c') vals
  | .brTable ls c => do
    -- `br_table [l₁, …, else d] (v₁, …, idx)`: the last value is the index; the others
    -- go to whichever target is taken. Targets are checked once per distinct label,
    -- against the first declared target's arity.
    let c' ← h.elabInstr c
    settleOperand loc c c' (cond := true)
    let cells := c'.info.cells
    let some idx := cells.back? | fail c.info "br_table needs an index"
    checkWith h c.info idx i32
    let vals := cells.pop
    let distinct := ls.foldl (fun acc l => if acc.any (·.desc == l.desc) then acc else acc ++ [l]) []
    let arity (l : Label) : ElabM (Option Nat) := do
      let k ← findLabel l
      return ((← get).labels[k]!.targets).map (·.size)
    let mut first : Option (Label × Nat) := none
    for l in distinct do
      if let some n ← arity l then
        if first.isNone then first := some (l, n)
    if let some (fl, n) := first then
      unless vals.size == n do
        fail loc s!"This instruction provides {vals.size} value(s) but {n} was/were expected."
      for l in distinct do
        if let some m ← arity l then
          unless m == n do
            fail l.loc s!"This branch target expects {m} value(s), while branch target '{fl.desc}' expects {n} value(s)."
    for l in distinct do deliver h loc l vals
    markUnreachable
    return some <| mk (.brTable ls c') #[]
  | .dispatch index cases default arms => do
    -- The arm labels become block labels, so they must be distinct.
    let mut seen : List String := []
    for (a, _) in arms do
      if seen.contains a.desc then fail a.loc s!"The dispatch arm '{a.desc}' is defined twice."
      seen := a.desc :: seen
    if countHoles index > 0 then fail index.info "A hole `_` cannot be used as a dispatch index."
    -- Typed as the equivalent blocks and lowered as them (`inlineBody`).
    inlineBody h i (lowerDispatch loc index cases default arms)
  | .match_ scrutinee arms default => do
    if countHoles scrutinee > 0 then fail scrutinee.info "A hole `_` cannot be used as a match scrutinee."
    -- Readable labels, fresh against the enclosing labels and those in the arms.
    let enclosing := (← get).labels.filterMap (·.name)
    let avoid := labelsOf default.desc ++ arms.flatMap (labelsOf ·.2.desc)
    let names := freshMatchLabels (avoid ++ enclosing) arms.length
    let labels : List Label := names.map (⟨·, loc⟩)
    -- Without test arms the lowering is the default alone, and the scrutinee is not part
    -- of it: upstream still types it on its own (`match_recover_scrutinee`) as one
    -- reference value (`match_scrut_reftype`, "Expected reference."), and drops it. Its
    -- typing is checked here, before the statement takes the stack.
    if arms.isEmpty then
      let st ← get
      modify fun s => { s with inlineEntry := false, blockArgs := #[] }
      let c ← one (← h.elabInstr scrutinee)
      match ← getT c with
      | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => pure ()
      | _ => fail scrutinee.info "Expected reference."
      modify fun s => { s with inlineEntry := st.inlineEntry, blockArgs := st.blockArgs }
    -- Typed as the equivalent blocks and lowered as them (`inlineBody`).
    inlineBody h i (lowerMatch loc labels scrutinee arms default.desc)
  | .select c a b => do
    let a' ← h.elabInstr a
    let b' ← h.elabInstr b
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let ca ← one a'
    let r ← joinCells h loc ca (← one b')
    return some <| mk (.select c' a' b') #[r]
  | .block l typ body => do
    let (body', res) ← elabBlock h l typ false body.desc expected
    return some <| mk (.block l typ ⟨body', body.loc⟩) res
  | .loop l typ body => do
    let (body', res) ← elabBlock h l typ true body.desc expected
    return some <| mk (.loop l typ ⟨body', body.loc⟩) res
  | .if_ l typ c t e => do
    let entry ← takeArgs h loc typ
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let declared ← declaredResults loc typ expected
    let single ← singleResult declared
    let info : LabelInfo := ⟨l.map (·.desc), if declared.isEmpty then none else some declared.toArray, [], false⟩
    let saved ← get
    modify fun s => { s with labels := info :: s.labels }
    let (t', st, rt) ← h.elabSeqFrom entry single t.desc
    modify fun s => { s with reachable := true }
    let (e', se, re) ← match e with
      | some e => do let (x, y, z) ← h.elabSeqFrom entry single e.desc; pure (some ⟨x, e.loc⟩, y, z)
      -- Without `else`, the parameters pass through as the results.
      | none => pure (none, entry, true)
    let info ← match (← get).labels with
      | i :: _ => pure i
      | [] => fail loc "label stack underflow"
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := rt || re || info.taken }
    let res ← if declared.isEmpty then do
        -- Inferred results: a branch's trailing nested block synthesizes, at its values'
        -- natural types, before the branches are joined (as in `elabBlock`).
        if typ.params.isEmpty then
          settleTrailingNested loc t.desc t'
          if let some eb := e then
            settleTrailingNested loc eb.desc ((e'.map (·.desc)).getD [])
        let exits := endExits rt st ++ endExits re se ++ info.collected
        joinExits h loc exits
      else do
        checkEnd h loc rt st declared.toArray
        checkEnd h loc re se declared.toArray
        pure declared.toArray
    return some <| mk (.if_ l typ c' ⟨t', t.loc⟩ e') res
  | .while_ l c step body => do
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let saved ← get
    modify fun s => { s with labels := ⟨l.map (·.desc), some #[], [], false⟩ :: s.labels }
    let (b', step', labelRestored) ← match step, l with
      | some st, none =>
        -- `lower_while` puts an unlabelled continue-expression in the same
        -- block as the body (`block @ step @ br`).  Elaborating the combined
        -- sequence keeps locals introduced by the body in scope for `step`.
        -- The pinned reference accepts residual values here.  Its synthetic
        -- zero-arity `br` follows this sequence, so those values are discarded
        -- at the branch rather than checked at the sequence end.
        let (all, _stack, _reach) ← h.elabSeq (body.desc ++ [st])
        -- `seqWith` emits exactly one `TypedInstr` for each input statement,
        -- including statement-level lowerings represented by `.sequence`.
        let n := body.desc.length
        let b := all.take n
        let some st' := all.drop n |>.head?
          | fail loc "while step elaboration produced no instruction"
        pure (b, some st', false)
      | _, _ =>
        -- A labelled stepped while lowers the body into an inner labelled
        -- block.  The step is outside that block, so body locals and its label
        -- are restored before the step is elaborated.  In particular, the
        -- while label must not be visible to the step.
        let (b, sb, rb) ← h.elabSeq body.desc
        if rb && !sb.isEmpty then fail loc "a `while` body leaves values"
        let some _ := l
          | pure (b, ← step.mapM h.elabInstr, false)
        modify fun s => { s with labels := s.labels.tail, locals := saved.locals }
        let step' ← step.mapM h.elabInstr
        pure (b, step', true)
    if labelRestored then
      modify fun s => { s with locals := saved.locals, reachable := true }
    else
      modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := true }
    return some <| mk (.while_ l c' step' ⟨b', body.loc⟩) #[]
  | _ => return none

def lane : ElabLane := ⟨"control", fun h i => elabLane h i⟩

/-- Check mode (`check_instruction`): a `do` block, `loop` or `if` with omitted results
and no parameters takes the expected type as its result, so its trailing value is
checked against it. A `do` block or `loop` with declared results and no parameters is
also in check position (upstream's `Block`/`Loop` arms do not depend on the annotation):
its declared results stand, a trailing nested block synthesizes (`trailingResult`), and
its value is then checked against `e`, as when no check mode applies
(`elabCheckedDescWith`). -/
def checked (h : Hooks) (e : IValType) (i : Instr Loc) : ElabM (Option TypedInstr) :=
  match i.desc with
  | .block _ typ _ | .loop _ typ _ =>
    if !typ.params.isEmpty then pure none
    else if typ.results.isEmpty then elabLane h i (some e)
    else do
      let some r ← elabLane h i (some e) | pure none
      checkWith h i.info (← one r) e
      pure (some r)
  | .if_ _ typ .. =>
    if typ.params.isEmpty && typ.results.isEmpty then elabLane h i (some e) else pure none
  | _ => pure none

end Silmaril.Wasm.Wax.Full.Elab.Control
