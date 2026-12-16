module

public import Silmaril.SSA.ExpressionReflection.Focus.Thms
public import Silmaril.SSA.ExpressionReflection.Model.Thms
import Silmaril.Proofs.SSA.ExpressionReflection.Consistency

/-! An exact consistency criterion in arbitrary signatures and contexts. -/

public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ : Ctx S}

/-- For arbitrary pure instructions, absence of a pure contradiction
is exactly realizability of the context in an action-tree model. -/
theorem possible_iff_model (Γ : Ctx S) :
    Possible Γ ↔ ∃ M : Model S, Nonempty (M.interp.ctx Γ) :=
  Proofs.possible_iff_model Γ

/-- Exact consistency criterion for λ_iter at any input context. -/
theorem possible_iff_separate (Γ : Ctx S) :
    Possible Γ ↔ ¬ Eqv (.inl .unit : Tm S .imp Γ (.sum .unit .unit)) (.inr .unit) :=
  Proofs.possible_iff_separate Γ

end SSA.ExpressionReflection
