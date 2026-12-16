module

public import Silmaril.SSA.LexicalReflection.Thms

/-! Packing genuinely recursive blocks in the original lexical relation. -/

@[expose] public section

namespace SSA.LexicalReflection.Examples

open LexEquations

/-- Two labels of the same type cycle indefinitely. There are no external exits. -/
def cycle (S : Sig) : Rgn S [] [] :=
  .wh [.unit, .unit] (.br .z .unit) fun _ x => match x with
    | .z => .br (.s .z) (.var .z)
    | .s .z => .br .z (.var .z)

theorem cycle_paper (S : Sig) : IsPaper (cycle S) :=
  ⟨trivial, fun _ x => match x with | .z => trivial | .s .z => trivial⟩

theorem cycle_unary (S : Sig) :
    Unary (unary (cycle S)) ∧ RegionEq (unary (cycle S)) (cycle S) :=
  ⟨unary_shape _, unary_eq _ (cycle_paper S)⟩

end SSA.LexicalReflection.Examples
