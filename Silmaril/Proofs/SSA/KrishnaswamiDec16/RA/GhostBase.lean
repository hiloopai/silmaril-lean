module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/GhostBase.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_equivariant_of_withGhostT (h : (M₀.withGhostTD16 El).Equivariant) : M₀.Equivariant := by
  rintro π ⟨k, a⟩ w
  have h1 := h π (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act) w
  rw [withGhostT_step_inl k a w] at h1
  exact (withGhostT_step_inl k (π • a) (π • w)).symm.trans h1

theorem proof_noInvent_of_withGhostT (h : (M₀.withGhostTD16 El).NoInvent) : M₀.NoInvent := by
  rintro ⟨k, a⟩ w O hstep o ho
  have h1 := h (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act) w O
    ((withGhostT_step_inl k a w).trans hstep) o ho
  rw [ActSig.supp_act] at h1 ⊢
  exact h1

theorem proof_localAct_of_withGhostT {k : S₀.Kind} {a : S₀.Arg k}
    (h : (M₀.withGhostTD16 El).LocalAct (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act)) :
    M₀.LocalAct ⟨k, a⟩ where
  safe := fun {h₀ g w} h0 hj => by
    have h1 := h.safe (h := h₀) (by rw [withGhostT_step_inl k a h₀]; exact h0) hj
    rwa [withGhostT_step_inl k a w] at h1
  frame := fun {h₀ g w O B b w'} h0 hj hstep hmem hsub hda hdw =>
    h.frame (h := h₀) (by rw [withGhostT_step_inl k a h₀]; exact h0) hj
      ((withGhostT_step_inl k a w).trans hstep) hmem hsub
      (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw
  move := fun {h₀ g w O B b w' h' g₂ w₂} h0 hj hstep hmem hsub hda hdw hj' hj₂ hd => by
    obtain ⟨w₂', O₂, hj₂', hstep₂, hmem₂⟩ :=
      h.move (h := h₀) (by rw [withGhostT_step_inl k a h₀]; exact h0) hj
        ((withGhostT_step_inl k a w).trans hstep) hmem hsub
        (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw hj' hj₂ hd
    exact ⟨w₂', O₂, hj₂', (withGhostT_step_inl k a w₂).symm.trans hstep₂, hmem₂⟩

end Machine

end SSA
