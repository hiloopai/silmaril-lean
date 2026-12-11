module

public import Silmaril.Logic.Lem.Directives.Family.Indexed.Defs

/-! # Substituting the result after checking the indexed case signature -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed.Case.Proofs
open Core
variable {d n m b : Nat} (ν : Numeric.Assignment b) (σ : Fin n → Ty m) (r : Ty m)

private theorem lift_at (a : Numeric.Ty n b) :
    ((lift a).erase ν).subst (Fin.cases r σ) = (a.erase ν).subst σ := by
  rw [lift, Numeric.Ty.erase_subst, Ty.subst_comp]
  rfl

private theorem arrows_at (ts : Fin d → Numeric.Ty n b) (t : Numeric.Ty n b) :
    ((arrows ts t).erase ν).subst σ =
      Ty.arrows (fun j => ((ts j).erase ν).subst σ) ((t.erase ν).subst σ) := by
  induction d with
  | zero => rfl
  | succ _ ih => exact congrArg (Ty.arr (((ts 0).erase ν).subst σ)) (ih _)

variable {w i ns p paths} {a : Numeric.Ty n b}

private theorem branch_at (u : Member (w := w) i ns p a) :
    ((branch u).erase ν).subst (Fin.cases r σ) = Ty.arrows (u.fields ν σ) r := by
  rw [branch, arrows_at]
  apply congrArg (fun ts => Ty.arrows ts r)
  funext j
  rw [lift_at, Numeric.Ty.erase_subst, Ty.subst_comp]
  rfl

theorem expected_at (ex : Bool) (ms : Members (w := w) i ns paths a) :
    ((expected ex ms).erase ν).subst (Fin.cases r σ) = (layoutAt ex ms ν σ).caseType r := by
  unfold expected
  rw [Numeric.Ty.erase, Ty.subst, lift_at, arrows_at]
  simp only [branch_at]
  cases ex <;> rfl

end Silmaril.Logic.Lem.Directives.Family.Indexed.Case.Proofs
