module

public import Silmaril.SSA.SSAReorder.Defs
import Silmaril.Proofs.SSA.SSAReorder.Renaming

/-! Recover the local renamings by looking up actual occurrences. -/

public section

namespace SSA.Ord.Proofs

variable {S : Sig} {E E' Γ Γ' Δ Δ' J J' V K : Ctx S}

-- Inverting a use cannot give a parameter in the fixed prefix.
private theorem tail_preimage (E : Ctx S) (ρ : Ren Γ V) {A : S.Ty}
    (x : Var (E ++ Γ) A) (y : Var V A) (h : Ren.appLift E ρ x = Var.appR E y) :
    ∃ z, ρ z = y ∧ x = Var.appR E z := by
  induction E with
  | nil => exact ⟨x, h, rfl⟩
  | cons _ _ ih =>
    cases x with
    | z => cases h
    | s x =>
      obtain ⟨z, hz, rfl⟩ := ih x (Var.s.inj h)
      exact ⟨z, hz, rfl⟩

/-- Every free variable on the left has a free variable on the right
with the same image in the common context. -/
theorem Blk.fv_match (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (h : HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u)))
    {A : S.Ty} (x : Var Γ A) (hx : a.FV (Var.appR E x)) :
    ∃ y, b.FV (Var.appR E' y) ∧ v y = u x := by
  subst E'
  subst Δ'
  have hh := Blk.fv_ren a j (Ren.appLift E u) _ hx
  rw [Ren.appLift_appR, ← eq_of_heq h] at hh
  obtain ⟨z, hf, hz⟩ := Ord.Blk.FV_of_ren _ _ _ b hh
  obtain ⟨w, hw, rfl⟩ := tail_preimage E v z (u x) hz
  exact ⟨w, hf, hw⟩

/-- Exact support lets us lift equality in an ambient context back to the
local contexts. The fixed prefix E need not occur in the block. -/
theorem Blk.exists_ren_of_common (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (hv : Inj v) (hk : Inj k)
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), a.FV (Var.appR E x)) (hj : a.Exact)
    (h : HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u))) :
    ∃ σ : Ren Γ Γ', ∃ μ : Ren J J', NP u v σ ∧ NP j k μ ∧
      HEq b (a.ren μ (Ren.appLift E σ)) := by
  subst E'
  subst Δ'
  have eq := eq_of_heq h
  have vars : names u ⊆ names v := by
    rintro ⟨A, y⟩ ⟨x, hxy⟩
    obtain ⟨w, _, hw⟩ := Blk.fv_match a b rfl rfl u v j k h x (hu x)
    exact ⟨w, hw.trans hxy⟩
  have labs : names j ⊆ names k := by
    rintro ⟨A, y⟩ ⟨x, hxy⟩
    have hx := Blk.occ_ren a j (Ren.appLift E u) x (hj x)
    rw [← eq] at hx
    obtain ⟨z, _, hz⟩ := Ord.Blk.Occ_of_ren _ _ _ b hx
    exact ⟨z, hz.trans hxy⟩
  obtain ⟨σ, hσ⟩ := exists_NP vars
  obtain ⟨μ, hμ⟩ := exists_NP labs
  refine ⟨σ, μ, hσ, hμ, heq_of_eq (Blk.ren_inj hk (appLift_inj E hv) _ _ ?_)⟩
  have h₁ : σ.comp v = u := by funext A x; exact hσ x
  have h₂ : μ.comp k = j := by funext A x; exact hμ x
  rw [Ord.Blk.ren_comp, ← Ren.appLift_comp, h₁, h₂]
  exact eq

theorem Blk.common_of_ren (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (σ : Ren Γ Γ') (μ : Ren J J') (hσ : NP u v σ) (hμ : NP j k μ)
    (h : HEq b (a.ren μ (Ren.appLift E σ))) :
    HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u)) := by
  subst E'
  subst Δ'
  have h₁ : σ.comp v = u := by funext A x; exact hσ x
  have h₂ : μ.comp k = j := by funext A x; exact hμ x
  rw [eq_of_heq h, Ord.Blk.ren_comp, ← Ren.appLift_comp, h₁, h₂]

theorem Blk.ren_surjective (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ) (σ : Ren Γ Γ') (μ : Ren J J')
    (h : HEq b (a.ren μ (Ren.appLift E σ)))
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var Γ' A), b.FV (Var.appR E' x)) (hj : b.Exact) (A : S.Ty) :
    Function.Surjective (@σ A) ∧ Function.Surjective (@μ A) := by
  subst E'
  subst Δ'
  rw [eq_of_heq h] at hu hj
  constructor
  · intro y
    obtain ⟨z, _, hz⟩ := Ord.Blk.FV_of_ren _ _ _ a (hu y)
    obtain ⟨w, hw, _⟩ := tail_preimage E σ z y hz
    exact ⟨w, hw⟩
  · intro y
    obtain ⟨z, _, hz⟩ := Ord.Blk.Occ_of_ren _ _ _ a (hj y)
    exact ⟨z, hz⟩

end SSA.Ord.Proofs
