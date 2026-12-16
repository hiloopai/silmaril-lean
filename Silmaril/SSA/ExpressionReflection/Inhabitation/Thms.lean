module

public import Silmaril.SSA.ExpressionReflection.Inhabitation.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Inhabitation

/-! Interpreting pure symbols without assuming their targets inhabited. -/

public section

namespace SSA.ExpressionReflection

variable {S : Sig} {Γ Δ : Ctx S} {A B : S.Ty}

/-- Every possible context has an inhabitation assignment, even for an
infinite signature with pure instructions into empty or sum types. -/
theorem exists_support (h : Possible Γ) :
    ∃ H : Support S, ∀ ⦃A : S.Ty⦄ (_ : Var Γ A), H.has A :=
  Proofs.exists_support h

theorem support_nonempty (H : Support S) (X : S.Base → Type) (A : S.Ty) :
    Nonempty (A.interp (H.base X)) ↔ H.has A :=
  Proofs.support_nonempty H X A

end SSA.ExpressionReflection
