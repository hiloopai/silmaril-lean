module

public import Silmaril.Logic.Lem.Classes.Dictionary.Defs
public import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Dictionary.Proofs
open Core

variable [TypeModel] {F : Fragment} {n d k : Nat} {Γ : Ctx n d}
  (ops : Hom Data.fragment F) (M : Model F) (hm : M.reduct ops = Data.model)
  (δ : TyEnv n) (ρ : Env δ Γ)

include hm

theorem project_eval {ts : Fin k → Ty n} (t : Term F Γ (type ts)) (i : Fin k) :
    (project ops t i).eval M δ ρ = get δ (t.eval M δ ρ) i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases <;>
      simp [project, get, Term.eval, Term.eval_map, hm, ih] <;> rfl

theorem get_pack {ts : Fin k → Ty n} (xs : ∀ i, Term F Γ (ts i)) (i : Fin k) :
    get δ ((pack ops xs).eval M δ ρ) i = (xs i).eval M δ ρ := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases <;>
      simp only [pack, get, type, Fin.cases_zero, Fin.cases_succ, Term.eval]
    all_goals rw [Term.eval_map, hm, Data.eval_pair]
    exact ih (fun j => xs j.succ) _

end Silmaril.Logic.Lem.Classes.Dictionary.Proofs
