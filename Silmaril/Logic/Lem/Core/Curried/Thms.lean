module

public import Silmaril.Logic.Lem.Core.Curried.Defs
import Silmaril.Proofs.Logic.Lem.Core.Curried

/-! # Specialization and computation of curried applications -/

public section

namespace Silmaril.Logic.Lem.Core

variable {n k m d : Nat} {F : Fragment} {Γ : Ctx n d}

theorem Ty.subst_arrows (as : Fin k → Ty m) (b : Ty m) (σ : Fin m → Ty n) :
    (Ty.arrows as b).subst σ = Ty.arrows (fun i => (as i).subst σ) (b.subst σ) := by
  induction k <;> simp only [Ty.arrows, Ty.subst, *]

variable [TypeModel] (δ : TyEnv n) (as : Fin k → Ty n) (b : Ty n)

@[simp] theorem Curried.uncurry_curry (f : Curried.Args δ as → Val δ b) (xs : Curried.Args δ as) :
    Curried.uncurry δ as b (Curried.curry δ as b f) xs = f xs :=
  Curried.Proofs.uncurry_curry δ as b f xs

theorem Term.eval_apps (M : Model F) (ρ : Env δ Γ)
    (f : Term F Γ (Ty.arrows as b)) (xs : ∀ i, Term F Γ (as i)) :
    (Term.apps f xs).eval M δ ρ =
      Curried.uncurry δ as b (f.eval M δ ρ) (fun i => (xs i).eval M δ ρ) :=
  Curried.Proofs.eval_apps δ as b M ρ f xs

end Silmaril.Logic.Lem.Core
