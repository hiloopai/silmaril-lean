module

public import Silmaril.Logic.Lem.ToHOL.Shared.Instances

public section
namespace Silmaril.Logic.Lem.ToHOL.Shared.Proofs
open Core Directives.Inline

variable {F : Fragment} {n m d : Nat} {Γ : Ctx n d} {a : Ty n}
  (M : Interpretation F) (δ : TyEnv m) (σ : Fin n → Ty m)

private theorem equation (x y : Term F Γ a) :
    letI := M.types
    ((Row.equation x y).instantiate σ).At M δ ↔
      (Row.equation x y).At M (fun i => (σ i).denote δ) := by
  let _ := M.types
  let η := fun i => (σ i).denote δ
  let Θ := fun i => (Γ i).subst σ
  have ec (i) : Val δ (Θ i) = Val η (Γ i) :=
    congrArg HOL.Pointed.carrier ((Γ i).denote_subst σ δ)
  have agree (t : Term F Γ a) (ρ : Env δ Θ) (xs : Env η Γ) (e : ∀ i, HEq (ρ i) (xs i)) :=
    eval_instantiate M.terms δ σ t (fun _ => rfl) ρ xs e
  constructor
  · intro h xs
    let ρ : Env δ Θ := fun i => cast (ec i).symm (xs i)
    have e : ∀ i, HEq (ρ i) (xs i) := fun _ => cast_heq _ _
    exact eq_of_heq ((agree x ρ xs e).symm.trans ((heq_of_eq (h ρ)).trans (agree y ρ xs e)))
  · intro h ρ
    let xs : Env η Γ := fun i => cast (ec i) (ρ i)
    have e : ∀ i, HEq (ρ i) (xs i) := fun _ => (cast_heq _ _).symm
    exact eq_of_heq ((agree x ρ xs e).trans ((heq_of_eq (h xs)).trans (agree y ρ xs e).symm))

theorem at_instantiate (x : Row F n) :
    letI := M.types
    (x.instantiate σ).At M δ ↔ x.At M (fun i => (σ i).denote δ) := by
  cases x with
  | goal p => exact equation M δ σ p (.bool true)
  | equation p q => exact equation M δ σ p q

end Silmaril.Logic.Lem.ToHOL.Shared.Proofs
