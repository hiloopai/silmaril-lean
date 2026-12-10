module

public import Silmaril.Logic.Lem.Core.Curried.Defs

public section

namespace Silmaril.Logic.Lem.Core.Curried.Proofs

variable {n k d : Nat} [TypeModel] (δ : TyEnv n) (as : Fin k → Ty n) (b : Ty n)

theorem uncurry_curry (f : Args δ as → Val δ b) (xs : Args δ as) :
    uncurry δ as b (curry δ as b f) xs = f xs := by
  induction k with
  | zero => exact congrArg f (funext fun i => i.elim0)
  | succ k ih =>
      rw [uncurry, curry, ih]
      apply congrArg f
      funext i
      cases i using Fin.cases <;> rfl

theorem eval_apps {F : Fragment} {Γ : Ctx n d} (M : Model F) (ρ : Env δ Γ)
    (f : Term F Γ (Ty.arrows as b)) (xs : ∀ i, Term F Γ (as i)) :
    (Term.apps f xs).eval M δ ρ =
      uncurry δ as b (f.eval M δ ρ) (fun i => (xs i).eval M δ ρ) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _ (.app f (xs 0)) (fun i => xs i.succ)

end Silmaril.Logic.Lem.Core.Curried.Proofs
