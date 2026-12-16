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

/-- The quoting theorem lets a λ_iter computation unfold once using
only lexical region rules, even if the body itself contains loops. -/
example {S : Sig} {Γ : Ctx S} {A B : S.Ty}
    (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (.iter a b))
      (quote (.let_ a (.case b (.var .z) (.iter (.var .z) b.wk₁₂)))) :=
  quote_eqv (.iter_beta a b)

end SSA.LexicalReflection.Examples
