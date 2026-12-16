module

public import Silmaril.Calculi.MLIRSSA.Ordered.Institution.Defs

/-! # Reduct of the standard state-passing interpretation -/

public section

namespace Silmaril.MLIRSSA.Ordered.Institution.Proofs

open CategoryTheory Silmaril.SSA.CalculusInstitution

variable {V : Type} {S T : Signature V}

theorem interpretation_reduct (f : S ⟶ T) (M : Model T.op) :
    interpretation (reduct f M) = Freyd.restrict (sigMap f) (interpretation M) := by
  refine Freyd.interp_ext rfl ?_ (fun e => nomatch e)
  intro p
  refine HEq.trans ?_ (Freyd.restrict_pop (sigMap f) (interpretation M) p).symm
  cases p with
  | read | step | resume => rfl
  | select w =>
    apply heq_of_eq
    apply ConcreteCategory.hom_ext
    rintro ⟨env, s⟩
    change action (reduct f M) (.select w) (env, s) = action M (.select w) (env, s)
    erw [action, action]
    cases h : w.read .nil env
    erw [h]
    rfl

end Silmaril.MLIRSSA.Ordered.Institution.Proofs
