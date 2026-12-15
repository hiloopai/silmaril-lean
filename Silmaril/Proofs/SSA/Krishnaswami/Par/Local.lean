module

public import Silmaril.SSA.Krishnaswami.Par.Local.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Local.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem LocalInv.proof_persInv {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) : M.PersInv L where
  frame := hL.frame
  move := fun hc hj hs hj' hj₂ hj₂' hd => by
    obtain ⟨w₂'', hj₂'', hs'⟩ := hL.move hc hj hs hj' hj₂ hd
    rwa [join_func hj₂' hj₂'']
  safe := hL.safe

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.SepAlg.proof_join_swap {h₁ h₂ u r₁ w : W} (h1 : Join h₂ u r₁) (h2 : Join h₁ r₁ w) :
    ∃ r₂, Join h₁ u r₂ ∧ Join h₂ r₂ w := by
  obtain ⟨hf, h3, h4⟩ := join_assoc' h2 h1
  exact join_assoc (join_comm h3) h4

theorem LocalInv.proof_exitsD_move {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) {D : Finset 𝔸}
    {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X} (h : M.ExitsD D c w B x w') :
    ∀ {h₀ g g₂ w₂ : W}, L c h₀ → Join h₀ g w → Join h₀ g₂ w₂ → Disjoint B (supp g₂) →
      ∃ h' w₂', Join h' g w' ∧ Join h' g₂ w₂' ∧ M.ExitsD D c w₂ B x w₂' := by
  induction h with
  | ret D x w =>
    intro h₀ g g₂ w₂ _ hj hj₂ _
    exact ⟨h₀, w₂, hj, hj₂, ExitsD.ret D x w₂⟩
  | step hs hd _ ih =>
    intro h₀ g g₂ w₂ hc hj hj₂ hB
    rw [Finset.disjoint_union_left] at hB
    obtain ⟨hm, hjm, hcm⟩ := hL.frame hc hj hs
    obtain ⟨w₂m, hj₂m, hs'⟩ := hL.move hc hj hs hjm hj₂ hB.1
    obtain ⟨h', w₂', hj', hj₂', he⟩ := ih hcm hjm hj₂m hB.2
    exact ⟨h', w₂', hj', hj₂', ExitsD.step hs' hd he⟩

theorem PExits.proof_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W} {s₁ s₂ : Finset 𝔸}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      Supports (↑s₁ : Set 𝔸) c₁ → Supports (↑s₂ : Set 𝔸) c₂ → s₁ ∪ s₂ ∪ supp w ⊆ D →
      ∃ B₂ B₁ w₂, M.ExitsD D c₂ w B₂ y w₂ ∧ M.ExitsD (D ∪ B₂) c₁ w₂ B₁ x w' ∧ B = B₂ ∪ B₁ := by
  induction h with
  | ret D x y w =>
    intro h₁ h₂ u r₁ s₁ s₂ _ _ _ _ _ _ _
    exact ⟨∅, ∅, w, ExitsD.ret D y w, ExitsD.ret _ x w, by simp⟩
  | @step D c₁ c₁' c₂ c₂' w wm w'' B B' x y hps hd _ ih =>
    intro h₁ h₂ u r₁ s₁ s₂ hc₁ hc₂ hu hw hs₁ hs₂ hD
    have hDs₁ : s₁ ⊆ D := fun a ha => hD (by simp [ha])
    have hDs₂ : s₂ ⊆ D := fun a ha => hD (by simp [ha])
    have hDw : supp w ⊆ D := fun a ha => hD (by simp [ha])
    obtain ⟨r₂, hr₂, hw₂⟩ := proof_join_swap hu hw
    cases hps with
    | left hs =>
      -- the first thread steps: move this step after the run of the second thread
      obtain ⟨h₁', hwm, hc₁'⟩ := hJ.frame hc₁ hw hs
      obtain ⟨hs₁', hswm⟩ := hs.supports hI hs₁
      have hD' : (s₁ ∪ supp w ∪ B) ∪ s₂ ∪ supp wm ⊆ D ∪ B := by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with ((((h | h) | h) | h) | h)
        · exact Or.inl (hDs₁ h)
        · exact Or.inl (hDw h)
        · exact Or.inr h
        · exact Or.inl (hDs₂ h)
        · have := hswm h
          simp only [Finset.mem_union] at this
          rcases this with (h | h) | h
          · exact Or.inl (hDs₁ h)
          · exact Or.inl (hDw h)
          · exact Or.inr h
      obtain ⟨B₂, B₁', w₂, e₂, e₁, rfl⟩ := ih hc₁' hc₂ hu hwm hs₁' hs₂ hD'
      obtain ⟨r₂', hr₂', hw₂'⟩ := proof_join_swap hu hwm
      have hB₂D := e₂.disjoint
      rw [Finset.disjoint_union_right] at hB₂D
      have hr₂w : supp (𝔸 := 𝔸) r₂ ⊆ supp w := by
        rw [hW _ _ _ hw₂]; exact Finset.subset_union_right
      obtain ⟨h₂', wₐ, hj, hjₐ, eₐ⟩ := hL.proof_exitsD_move e₂ hc₂ hw₂' hw₂
        (hB₂D.1.mono_right (hr₂w.trans hDw))
      -- the frames of the first thread, before and after the run of the second
      obtain ⟨r₁', hr₁', hwₐ⟩ := proof_join_swap hr₂ hjₐ
      obtain ⟨r₁'', hr₁'', hw₂''⟩ := proof_join_swap hr₂' hj
      have er : r₁'' = r₁' := join_func hr₁'' hr₁'
      subst er
      have hsupₐ := eₐ.exits.supp_subset_union hI hs₂
      have hBr : Disjoint B (supp r₁'') := by
        rw [Finset.disjoint_left]
        intro a haB har
        have h1 : a ∈ supp (𝔸 := 𝔸) wₐ := by
          rw [hW _ _ _ hwₐ]; exact Finset.mem_union_right _ har
        have h2 := hsupₐ (by rw [supp_prod]; exact Finset.mem_union_right _ h1)
        simp only [Finset.mem_union] at h2
        rcases h2 with (h2 | h2) | h2
        · exact Finset.disjoint_left.1 hd haB (hDs₂ h2)
        · exact Finset.disjoint_left.1 hd haB (hDw h2)
        · exact Finset.disjoint_left.1 hB₂D.2 h2 haB
      have hstep := hJ.move hc₁ hw hs hwm hwₐ hw₂'' hBr
      refine ⟨B₂, B ∪ B₁', wₐ, eₐ.mono Finset.subset_union_left, ?_, ?_⟩
      · refine ExitsD.step hstep ?_ ?_
        · rw [Finset.disjoint_union_right]
          exact ⟨hd, hB₂D.2.symm⟩
        · rwa [Finset.union_right_comm]
      · exact Finset.union_left_comm _ _ _
    | right hs =>
      -- the second thread steps
      obtain ⟨h₂', hwm, hc₂'⟩ := hL.frame hc₂ hw₂ hs
      obtain ⟨hs₂', hswm⟩ := hs.supports hI hs₂
      obtain ⟨r₁', hr₁', hw₁'⟩ := proof_join_swap hr₂ hwm
      have hD' : s₁ ∪ (s₂ ∪ supp w ∪ B) ∪ supp wm ⊆ D ∪ B := by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with ((h | ((h | h) | h)) | h)
        · exact Or.inl (hDs₁ h)
        · exact Or.inl (hDs₂ h)
        · exact Or.inl (hDw h)
        · exact Or.inr h
        · have := hswm h
          simp only [Finset.mem_union] at this
          rcases this with (h | h) | h
          · exact Or.inl (hDs₂ h)
          · exact Or.inl (hDw h)
          · exact Or.inr h
      obtain ⟨B₂', B₁, w₂, e₂, e₁, rfl⟩ := ih hc₁ hc₂' hr₁' hw₁' hs₁ hs₂' hD'
      refine ⟨B ∪ B₂', B₁, w₂, ExitsD.step hs hd e₂, ?_, ?_⟩
      · rwa [← Finset.union_assoc]
      · exact (Finset.union_assoc _ _ _).symm

end Machine

end SSA
