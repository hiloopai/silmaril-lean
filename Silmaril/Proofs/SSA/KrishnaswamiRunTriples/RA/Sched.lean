module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

theorem RPoolStep.proof_view_main_le_of (hvg : ViewGrows MR) {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} (h : RPoolStep MR c m B c' m') : c.2.view Thr.main ≤ c'.2.view Thr.main := by
  have hset : ∀ (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸), 𝒱.view i ≤ V →
      𝒱.view Thr.main ≤ (𝒱.setView i V).view Thr.main := fun 𝒱 i V hV => by
    by_cases e : Thr.main = i
    · subst e
      rw [Views.view_setView_self]
      exact hV
    · rw [Views.view_setView_of_ne _ e]
  cases h with
  | @base σ 𝒱 i k v κ _ _ _ b V' _ hact _ _ =>
    exact hset 𝒱 i V' (hvg k v _ m B b V' m' hact)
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

end RAV

end SSA
