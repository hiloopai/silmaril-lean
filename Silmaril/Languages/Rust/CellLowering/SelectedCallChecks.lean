module

import Silmaril.Languages.Rust.CellLowering.SelectedCall.Thms
meta import Silmaril.Languages.Rust.CellLowering.Defs
meta import Silmaril.Languages.Rust.CellLowering.Lower
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Frontend.SelectedRange
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.SelectedRange
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Lean.Elab.Tactic.Cbv

/-! A concrete handoff from the opt-in `.ranges` expression entry to the
existing Cell call-admission relation, without changing either profile. -/

namespace Silmaril.Languages.Rust.CellLowering

open Grammar

private def putName : Ident := ⟨⟨0, 3⟩, "put", false⟩
private def cellName : Ident := ⟨⟨4, 5⟩, "c", false⟩
private def wordName : Ident := ⟨⟨7, 8⟩, "n", false⟩
private def args : List Expr := [.path cellName.span cellName [], .path wordName.span wordName []]
private def call : Expr := .call ⟨0, 10⟩ (.path putName.span putName []) args

private def children : List TokenTree :=
  [.leaf ⟨4, 5⟩ (.word "c"), .leaf ⟨5, 6⟩ (.punct ',' .alone),
    .leaf ⟨7, 8⟩ (.word "n"), .leaf ⟨8, 9⟩ (.punct ',' .alone)]

private def suffix : List TokenTree := [.leaf ⟨10, 11⟩ (.punct ';' .alone)]
private def trees : List TokenTree :=
  .leaf putName.span (.word "put") :: .group .paren ⟨3, 4⟩ ⟨9, 10⟩ children :: suffix

private theorem noMarker : ¬ ParenRangeDot children := by
  intro h
  simp only [children] at h
  repeat first | cases h | (rename_i h; obtain ⟨_, _, h, _⟩ := h; cases h)

private theorem tight : ProductionTightExprPrefix 11 15 trees call suffix := by
  refine .atomWithSuffix (atom := .path putName.span putName [])
    (by rintro ⟨_, _, _, h⟩; cases h) (by rintro ⟨_, _, _, h⟩; cases h) ?_
    (.call (op := ⟨3, 4⟩) (cl := ⟨9, 10⟩) (args := args) (children := children)
      (afterCall := suffix) ?_ (.stop ?_ ?_))
  · cbv
  · cbv
  · rintro ⟨_, _, _, _, h⟩; cases h
  · rintro ⟨⟨_, _, _, h⟩, _⟩; cases h

private theorem selected : SelectedExprPrefix 11 16 trees (.operand call) suffix := by
  refine .operand ?_ (.legacy ⟨?_, ?_, ?_⟩ tight) ?_ ?_
  · rintro ⟨_, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, _, _, h, marked⟩; cases h; exact noMarker marked
  · intro h; cases h
  · rintro ⟨_, _, h, _⟩; cases h
  · rintro ⟨_, h⟩; cases h

private def binding : Binding := ⟨"put", .set⟩
private def linkage : Linkage :=
  ⟨((Frontend.parseFile "fn put(c: &Cell<i32>, n: i32) { c.set(n) }").toOption.map
    (·.items)).getD [], [binding]⟩
private def locals : Locals := [("c", .cellRef 2), ("n", .word 20)]
private def lowered : LocatedCall := ⟨⟨0, 10⟩, binding, [.cellRef 2, .word 20], ⟨2, .set 20⟩⟩

/-- The selected prefix preserves the semicolon sibling and supplies the very
same `Expr` that the existing admission relation turns into the set action. -/
theorem selectedBareCall_handoff :
    Parser.expressionPrefix .ranges 16 11 trees = .ok (.operand call, suffix) ∧
      Call linkage locals call lowered := by
  refine ⟨expressionPrefix_ranges_of_derivation selected, .direct (name := putName)
    (operands := args) ?_ ?_ ?_ ?_⟩
  · rfl
  · cbv
  · cbv
  · rfl

#print axioms selectedBareCall_handoff

example : ((lex "put(c, n,);").bind group).map (fun stream => (stream.eofByte, stream.trees)) =
    .ok (11, trees) := by cbv

#guard match lowerCall linkage locals call with
  | .ok actual => decide (actual.val = lowered)
  | .error _ => false

example : Frontend.parseExprWith .ranges "put(c, n,)" = .ok (.operand call) := by cbv
example : Frontend.parseExpr "put(c, n,)" = .ok call := by cbv

#guard match lowerCall linkage [] call with
  | .error err => decide (err = ⟨⟨4, 5⟩, .unresolvedOperand⟩)
  | .ok _ => false

-- Both forms parse as ordinary operands; the existing admission check still rejects them.
private def loweringError (source : String) : Option SourceError := do
  let .operand expr ← (Frontend.parseExprWith .ranges source).toOption | none
  match lowerCall linkage locals expr with
  | .error err => some err
  | .ok _ => none

#guard loweringError "c.set(n)" = some ⟨⟨0, 8⟩, .expectedDirectCall⟩
#guard loweringError "<Cell<i32>>::set(c, n)" = some ⟨⟨0, 16⟩, .unsupportedPath⟩

private def rangeArg : RangeEnabledExpr :=
  .range ⟨some (.natLit ⟨7, 8⟩ "1"), ⟨.exclusive, ⟨8, 9⟩, ⟨9, 10⟩, none, .alone⟩,
    some (.natLit ⟨10, 11⟩ "2")⟩

-- A marked bare call really takes the selected call branch. Its result is
-- `.group`, not `.operand Expr`, so the Cell admission relation does not
-- accept it as input (there is no adapter from selected groups).
example : Frontend.parseExprWith .ranges "put(c, 1..2,)" =
    .ok (.group (.call putName ⟨3, 4⟩ ⟨12, 13⟩
      [.operand (.path cellName.span cellName []), rangeArg] [⟨5, 6⟩, ⟨11, 12⟩])) := by cbv

private def peekSource := "r#peek(c);"
private def peekName : Ident := ⟨⟨0, 6⟩, "peek", true⟩
private def peekOperand : Expr := .path ⟨7, 8⟩ ⟨⟨7, 8⟩, "c", false⟩ []
private def peekCall : Expr := .call ⟨0, 9⟩ (.path peekName.span peekName []) [peekOperand]
private def peekChildren : List TokenTree := [.leaf ⟨7, 8⟩ (.word "c")]
private def peekSuffix : List TokenTree := [.leaf ⟨9, 10⟩ (.punct ';' .alone)]
private def peekTrees : List TokenTree :=
  .leaf peekName.span (.word "r#peek") :: .group .paren ⟨6, 7⟩ ⟨8, 9⟩ peekChildren :: peekSuffix

private def peekStream : TokenStream := ((lex peekSource).bind group).toOption.get (by cbv)

private theorem peekSelected : SelectedExprPrefix 10 10 peekTrees (.operand peekCall) peekSuffix := by
  refine .operand (by rintro ⟨_, _, h, _⟩; cases h) (.legacy ⟨?_, ?_, ?_⟩ ?_)
    (by rintro ⟨_, _, h, _⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · rintro ⟨_, _, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, _, _, h, marked⟩; cases h
    change ParenRangeDot [_] at marked
    cases marked with
    | here dot => obtain ⟨_, _, p, _⟩ := dot; cases p
    | later rest => cases rest with
      | here dot => obtain ⟨_, _, p, _⟩ := dot; cases p
  · intro h; cases h
  · refine .atomWithSuffix (atom := .path peekName.span peekName [])
      (by rintro ⟨_, _, _, h⟩; cases h) (by rintro ⟨_, _, _, h⟩; cases h) ?_
      (.call (op := ⟨6, 7⟩) (cl := ⟨8, 9⟩) (args := [peekOperand]) (children := peekChildren)
        (afterCall := peekSuffix) ?_ (.stop ?_ ?_))
    · cbv
    · cbv
    · rintro ⟨_, _, _, _, h⟩; cases h
    · rintro ⟨⟨_, _, _, h⟩, _⟩; cases h

private def peekBinding : Binding := ⟨"peek", .get⟩
private def peekLinkage : Linkage :=
  ⟨((Frontend.parseFile "fn peek(c: &Cell<i32>) -> i32 { c.get() }").toOption.map
    (·.items)).getD [], [peekBinding]⟩
private def peekLocals : Locals := [("c", .cellRef 3)]

/-- A raw-spelled callee resolves by identifier text; unlike the write fixture,
this is a one-argument read and lowers to `.get` without a word operand. -/
theorem selectedRawPeek_handoff :
    (do let input ← (lex peekSource).bind group
        Parser.expressionPrefix .ranges 10 input.eofByte input.trees) = .ok (.operand peekCall, peekSuffix) ∧
    Parser.expressionPrefix .legacy 10 10 peekTrees = .ok (peekCall, peekSuffix) ∧
    (lowerCall peekLinkage peekLocals peekCall).map Subtype.val =
      .ok ⟨⟨0, 9⟩, peekBinding, [.cellRef 3], ⟨3, .get⟩⟩ := by
  have layout : (peekStream.eofByte, peekStream.trees) = (10, peekTrees) := by cbv
  have eof : peekStream.eofByte = 10 := congrArg Prod.fst layout
  have treesEq : peekStream.trees = peekTrees := congrArg Prod.snd layout
  have grouped : (lex peekSource).bind group = .ok peekStream := by cbv
  have selected : SelectedExprPrefix peekStream.eofByte 10 peekStream.trees (.operand peekCall) peekSuffix := by
    rw [eof, treesEq]
    exact peekSelected
  obtain ⟨ranges, legacy, lowered⟩ := selectedBareCall_lower (linkage := peekLinkage) (locals := peekLocals)
    (binding := peekBinding) (args := [.cellRef 3]) (action := ⟨3, .get⟩)
    grouped selected (by cbv) (by cbv) rfl
  exact ⟨ranges, by simpa only [eof, treesEq, peekCall] using legacy, lowered⟩

-- The same parsed call still resolves and reads a local when that local is
-- an ordinary shared reference. It fails the typed action, not syntax or lookup.
private def sharedLocals : Locals := [("c", .sharedRef 3)]
example : peekLinkage.resolve sharedLocals peekName = .ok peekBinding := by cbv
example : [peekOperand].mapM (readOperand sharedLocals) = .ok [.sharedRef 3] := by cbv

#guard match lowerCall peekLinkage sharedLocals peekCall with
  | .error err => decide (err = ⟨⟨0, 9⟩, .wrongArgumentType⟩)
  | .ok _ => false

#print axioms lowerCall_eq_ok_iff
#print axioms selectedBareCall_lower
#print axioms selectedRawPeek_handoff

end Silmaril.Languages.Rust.CellLowering
