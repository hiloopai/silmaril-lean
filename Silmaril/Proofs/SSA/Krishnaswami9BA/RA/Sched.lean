module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

theorem RPoolExits.proof_exitsV {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (h : RPoolExits MR c m B x m') : ∃ V, RPoolExitsV MR c m B x V m' := by
  induction h with
  | done hx => exact ⟨_, .done hx⟩
  | step hs _ ih =>
    obtain ⟨V, hV⟩ := ih
    exact ⟨V, .step hs hV⟩

theorem RPoolDiverges.proof_of_step {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hs : RPoolStep MR c m B c' m') (h : RPoolDiverges MR c' m') : RPoolDiverges MR c m := by
  obtain ⟨𝓓, h0, hstep⟩ := h
  refine ⟨fun c₁ m₁ => 𝓓 c₁ m₁ ∨ (c₁ = c ∧ m₁ = m), Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro c₁ m₁ (h1 | ⟨rfl, rfl⟩)
  · rcases hstep _ _ h1 with hb | ⟨B', c₂, m₂, hs', hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨B', c₂, m₂, hs', Or.inl hd'⟩
  · exact Or.inr ⟨B, c', m', hs, Or.inl h0⟩

section Over

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

theorem RPoolStep.proof_view_main_le {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep R.MR c m B c' m') : c.2.view Thr.main ≤ c'.2.view Thr.main := by
  have hset : ∀ (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸), 𝒱.view i ≤ V →
      𝒱.view Thr.main ≤ (𝒱.setView i V).view Thr.main := fun 𝒱 i V hV => by
    by_cases e : Thr.main = i
    · subst e
      rw [Views.view_setView_self]
      exact hV
    · rw [Views.view_setView_of_ne _ e]
  cases h with
  | @base σ 𝒱 i k v κ _ _ _ b V' _ hact _ _ =>
    exact hset 𝒱 i V' (R.act_erase k v _ m B b V' m' hact).2
  | @fork σ 𝒱 i κ _ a _ _ _ _ =>
    show 𝒱.view Thr.main ≤ (𝒱.setView (Sum.inl a) (𝒱.view i)).view Thr.main
    rw [Views.view_setView_of_ne _
      (show (Thr.main : Thr 𝔸) ≠ Sum.inl a from fun e => by cases e)]
  | @join σ 𝒱 i a κ _ _ _ =>
    show 𝒱.view Thr.main ≤
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a).view Thr.main
    rw [Views.view_dropThr_of_ne _
      (show (Thr.main : Thr 𝔸) ≠ Sum.inl a from fun e => by cases e)]
    exact hset 𝒱 i _ (RA.View.le_sup_left _ _)
  | detach _ _ => exact le_rfl
  | @newlock σ 𝒱 i κ _ ℓ _ _ _ _ =>
    show 𝒱.view Thr.main ≤ (𝒱.setLock ℓ (𝒱.view i)).view Thr.main
    rw [Views.view_setLock]
  | @acquire σ 𝒱 i ℓ κ _ _ _ =>
    show 𝒱.view Thr.main ≤ ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ).view Thr.main
    rw [Views.view_dropLock]
    exact hset 𝒱 i _ (RA.View.le_sup_left _ _)
  | @release σ 𝒱 i ℓ κ _ _ _ =>
    show 𝒱.view Thr.main ≤ (𝒱.setLock ℓ (𝒱.view i)).view Thr.main
    rw [Views.view_setLock]
  | @destroy σ 𝒱 i ℓ κ _ _ _ =>
    show 𝒱.view Thr.main ≤ ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ).view Thr.main
    rw [Views.view_dropLock]
    exact hset 𝒱 i _ (RA.View.le_sup_left _ _)

end Over

end RAV

end SSA
