module

public import Silmaril.SSA.RestrictiveExits.Formula
public import Silmaril.Proofs.SSA.RestrictiveExits.Separation

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg

open _root_.SSA.RestrictiveTest
open scoped _root_.SSA.Conservativity.Uniformity

private def Fixed {X} [SMul (FinPerm ℕ) X] (x : X) := ∀ π : FinPerm ℕ, π 0 = 0 → π • x = x

private theorem fixed_name {x : ℕ} (h : Fixed x) : x = 0 := by
  have hp : supp (𝔸 := ℕ) x ⊆ {0} := supp_subset (fun π k => h π (k 0 (by simp)))
  rw [supp_name] at hp
  exact Finset.mem_singleton.mp (hp (Finset.mem_singleton_self _))

private theorem fixed_ty (A : sig.Ty) (x : model.ty A) : ∃ y : model.ty A, Fixed y := by
  induction A with
  | base b =>
    cases b
    case tid | lck => exact ⟨(0 : ℕ), fun _ h => h⟩
    all_goals exact ⟨(), fun _ _ => rfl⟩
  | unit => exact ⟨(), fun _ _ => rfl⟩
  | zero => exact x.elim
  | prod A B ih ik =>
    obtain ⟨a, ha⟩ := ih x.1
    obtain ⟨b, hb⟩ := ik x.2
    exact ⟨(a,b), fun π h => congrArg₂ Prod.mk (ha π h) (hb π h)⟩
  | sum A B ih ik =>
    cases x with
    | inl x =>
      obtain ⟨a, ha⟩ := ih x
      exact ⟨.inl a, fun π h => congrArg Sum.inl (ha π h)⟩
    | inr x =>
      obtain ⟨b, hb⟩ := ik x
      exact ⟨.inr b, fun π h => congrArg Sum.inr (hb π h)⟩

private theorem fixed_env (Γ : Ctx sig) (γ : model.env Γ) : ∃ δ : model.env Γ, Fixed δ := by
  induction Γ with
  | nil => exact ⟨(), fun _ _ => rfl⟩
  | cons A Γ ih =>
    obtain ⟨δ, hd⟩ := ih γ.1
    obtain ⟨a, ha⟩ := fixed_ty A γ.2
    exact ⟨(δ,a), fun π h => congrArg₂ Prod.mk (hd π h) (ha π h)⟩

theorem no_formula : NoFormula outer := by
  intro Γ P γ
  obtain ⟨δ, hd⟩ := fixed_env Γ γ
  let p : Distinct := P.at δ
  have hp : Fixed p := fun π h => (P.at_smul π δ).symm.trans (congrArg P.at (hd π h))
  have h₁ : Fixed p.val.1 := fun π h => congrArg (fun x : Distinct => x.val.1) (hp π h)
  have h₂ : Fixed p.val.2 := fun π h => congrArg (fun x : Distinct => x.val.2) (hp π h)
  exact p.property ((fixed_name h₁).trans (fixed_name h₂).symm)

end Silmaril.SSA.RestrictiveExits.Witness.Proofs
