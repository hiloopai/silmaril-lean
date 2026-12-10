module

import Silmaril.Languages.Rust.Relations.Thms
import Silmaril.Languages.Rust.Quotation.Defs
meta import Silmaril.Languages.Rust.Quotation.Defs
import Silmaril.Languages.Rust.CellLowering.SelectedCall.Thms
import all Silmaril.Languages.Rust.Quotation.Productions
import all Silmaril.Languages.Rust.CellLowering.Lower
import all Silmaril.Languages.Rust.Frontend.SelectedRange
import all Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
import all Init.Data.Array.BinSearch
meta import Lean.Elab.Tactic.Cbv

namespace Silmaril.Languages.Rust.Relations

open CellLowering Silmaril.Semantics.Rust
open scoped Silmaril.Languages.Rust.Quotation SetRel

-- `SetRel` inherits these bounds from `Set` at each fixed pair of carriers.
section Lattice

variable {A B : Type*} (pair : A × B) (R S : SetRel A B) (family : Set (SetRel A B))

example : pair ∈ R ⊓ S ↔ pair ∈ R ∧ pair ∈ S := Iff.rfl
example : pair ∈ R ⊔ S ↔ pair ∈ R ∨ pair ∈ S := Iff.rfl
example : pair ∈ sInf family ↔ ∀ relation ∈ family, pair ∈ relation := Set.mem_sInter
example : pair ∈ sSup family ↔ ∃ relation ∈ family, pair ∈ relation := Set.mem_sUnion

end Lattice

private def bare : Expr := rust%[expr| r#"put(c, n,)"#]
private def selected : RangeEnabledExpr := rust%[rangeExpr| r#"put(c, n,)"#]
private def imports : File := rust%[file| r#"fn put(c: &Cell<i32>, n: i32) { c.set(n) }"#]
private def binding : Binding := ⟨"put", .set⟩
private def linkage : Linkage := ⟨imports.items, [binding]⟩
private def locals : Locals := [("c", .cellRef 2), ("n", .word 20)]
private def located : LocatedCall := ⟨⟨0, 10⟩, binding, [.cellRef 2, .word 20], ⟨2, .set 20⟩⟩

private theorem sameAst : selected = .operand bare := rfl

private theorem selectedParses : ("put(c, n,)", selected) ∈ parses .rangeExpr := by
  change Quotation.parse .rangeExpr "put(c, n,)" = .ok selected
  cbv

private theorem admitted : Call linkage locals bare located :=
  lowerCall_eq_ok_iff.mp (by cbv)

/-- Parsing, selecting the legacy operand, admitting the call and projecting its
located action compose in source-to-target order. -/
private theorem quotedAction : ("put(c, n,)", (⟨2, .set 20⟩ : RustBelt.Action)) ∈
    parses .rangeExpr ○ selectedOperands ○ cellCalls linkage locals ○
      Function.graph LocatedCall.action :=
  ⟨located, ⟨bare, ⟨selected, selectedParses, sameAst⟩, admitted⟩, rfl⟩

/-- Restrict the same Cell relation to ASTs produced by the selected parser. -/
private theorem restrictedCall : (bare, located) ∈
    fragment (parses .rangeExpr ○ selectedOperands).cod ○ cellCalls linkage locals :=
  mem_fragment_comp.mpr ⟨⟨"put(c, n,)", ⟨selected, selectedParses, sameAst⟩⟩, admitted⟩

private def sharedLocals : Locals := [("c", .sharedRef 2), ("n", .word 20)]

/-- The same AST can fail admission when an ordinary shared reference is supplied. -/
private theorem sharedRejected (call : LocatedCall) : (bare, call) ∉ cellCalls linkage sharedLocals := by
  intro h
  have checked := lowerCall_eq_ok_iff.mpr h
  have failure : (lowerCall linkage sharedLocals bare).map Subtype.val =
      .error ⟨⟨0, 10⟩, .wrongArgumentType⟩ := by cbv
  rw [failure] at checked
  cases checked

private def rangeArgument : RangeEnabledExpr := rust%[rangeExpr| r#"put(c, 1..2,)"#]

example : rangeArgument = .group (.call ⟨⟨0, 3⟩, "put", false⟩ ⟨3, 4⟩ ⟨12, 13⟩
    [.operand (.path ⟨4, 5⟩ ⟨⟨4, 5⟩, "c", false⟩ []),
      .range ⟨some (.natLit ⟨7, 8⟩ "1"), ⟨.exclusive, ⟨8, 9⟩, ⟨9, 10⟩, none, .alone⟩,
        some (.natLit ⟨10, 11⟩ "2")⟩] [⟨5, 6⟩, ⟨11, 12⟩]) := rfl

-- A selected argument list retains its group and has no legacy operand edge.
private theorem rangeGroupRejected (expr : Expr) : (rangeArgument, expr) ∉ selectedOperands := by
  intro h
  change rangeArgument = .operand expr at h
  cases h

#print axioms quotedAction
#print axioms restrictedCall
#print axioms sharedRejected
#print axioms rangeGroupRejected

end Silmaril.Languages.Rust.Relations
