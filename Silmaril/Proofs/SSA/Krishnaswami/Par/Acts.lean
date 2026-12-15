module

public import Silmaril.SSA.Krishnaswami.Par.Acts.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Acts.lean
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

theorem LocalAct.proof_persAct {a : S.Act} (ha : M.LocalAct a) : M.PersAct a where
  safe := ha.safe
  frame := ha.frame
  move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd => by
    obtain ⟨w₂'', O₂, hj₂'', hstep₂, hmem₂⟩ := ha.move h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
    rw [join_func hj₂' hj₂'']
    exact ⟨O₂, hstep₂, hmem₂⟩

theorem Acts.proof_node {𝒜 : S.Act → Prop} {a : S.Act} {κ : S.R a → Tree S.R X}
    (h : Acts 𝒜 (Tree.node a κ)) : 𝒜 a ∧ ∀ r, Acts 𝒜 (κ r) := by
  obtain ⟨I, hI, hstep⟩ := h
  exact ⟨(hstep _ a κ hI rfl).1, fun r => ⟨I, (hstep _ a κ hI rfl).2 r, hstep⟩⟩

theorem _root_.SSA.NomSepAlg.proof_supp_emp : supp (𝔸 := 𝔸) (SepAlg.emp : W) = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun π _ => NomSepAlg.smul_emp π)

theorem PersAct.proof_step_move (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} {κ : S.R a → Tree S.R X}
    (ha : M.PersAct a) {h g w w' h' g₂ w₂ w₂' : W} {B : Finset 𝔸} {c' : Tree S.R X}
    (h0 : M.step a h ≠ none) (hj : Join h g w) (hs : M.Step (Tree.node a κ) w B c' w')
    (hj' : Join h' g w') (hj₂ : Join h g₂ w₂) (hj₂' : Join h' g₂ w₂')
    (hd : Disjoint B (supp g₂)) : M.Step (Tree.node a κ) w₂ B c' w₂' := by
  obtain ⟨a', κ', O, b, hc, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs
  have ha' : a = a' := Tree.node_act_inj hc
  subst ha'
  have hκ : κ = κ' := Tree.node_inj hc
  subst hκ
  have hda : Disjoint B (supp a) := by
    obtain ⟨s, hs, hds⟩ := hav
    exact hds.mono_right (supp_subset (Tree.supports_node_act hs))
  obtain ⟨O₂, hstep₂, hmem₂⟩ := ha.move h0 hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd
  have hw := hW _ _ _ hj
  have hw' := hW _ _ _ hj'
  refine ⟨a, κ, O₂, b, rfl, hstep₂, hmem₂, ?_, hav, ?_, rfl⟩
  · intro n hn
    have h1 := hsub hn
    rw [supp_prod, hw'] at h1
    rw [supp_prod, hW _ _ _ hj₂']
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact (Finset.disjoint_left.1 hdw hn (by rw [hw]; exact Finset.mem_union_right _ h1)).elim
  · rw [hW _ _ _ hj₂, Finset.disjoint_union_right]
    exact ⟨hdw.mono_right (by rw [hw]; exact Finset.subset_union_left), hd⟩

theorem proof_persInv_acts (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) :
    M.PersInv (fun (c : Tree S.R X) (h : W) => Acts 𝒜 c ∧ ¬ M.Faults c h) where
  frame := by
    rintro c h g w B c' w' ⟨hA, hnf⟩ hj hs
    have hs' := hs
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs'
    have ha := h𝒜 a hA.proof_node.1
    have h0 : M.step a h ≠ none := fun e => hnf ⟨_, _, a, κ, Reaches.refl _ _, rfl, e⟩
    have hda : Disjoint B (supp a) := by
      obtain ⟨s, hs, hds⟩ := hav
      exact hds.mono_right (supp_subset (Tree.supports_node_act hs))
    obtain ⟨h', hj'⟩ := ha.frame h0 hj hstep hmem hsub hda hdw
    have halone : M.Step (Tree.node a κ) h B (κ b) h' :=
      ha.proof_step_move hW h0 hj hs hj' (join_emp h) (join_emp h')
        (by rw [NomSepAlg.proof_supp_emp]; exact Finset.disjoint_empty_right _)
    refine ⟨h', hj', hA.proof_node.2 b, ?_⟩
    rintro ⟨c'', w'', a₂, κ₂, hr, e, hn⟩
    exact hnf ⟨c'', w'', a₂, κ₂, Reaches.step halone hr, e, hn⟩
  move := by
    rintro c h g w B c' w' h' g₂ w₂ w₂' ⟨hA, hnf⟩ hj hs hj' hj₂ hj₂' hd
    have hs' := hs
    obtain ⟨a, κ, O, b, rfl, -⟩ := hs'
    have h0 : M.step a h ≠ none := fun e => hnf ⟨_, _, a, κ, Reaches.refl _ _, rfl, e⟩
    exact (h𝒜 a hA.proof_node.1).proof_step_move hW h0 hj hs hj' hj₂ hj₂' hd
  safe := by
    rintro c h g w a κ ⟨hA, hnf⟩ hj rfl
    have h0 : M.step a h ≠ none := fun e => hnf ⟨_, _, a, κ, Reaches.refl _ _, rfl, e⟩
    exact (h𝒜 a hA.proof_node.1).safe h0 hj

theorem proof_localInv_acts (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.LocalAct a) :
    M.LocalInv (fun (c : Tree S.R X) (h : W) => Acts 𝒜 c ∧ ¬ M.Faults c h) where
  frame := (proof_persInv_acts hW fun a ha => (h𝒜 a ha).proof_persAct).frame
  safe := (proof_persInv_acts hW fun a ha => (h𝒜 a ha).proof_persAct).safe
  move := by
    rintro c h g w B c' w' h' g₂ w₂ ⟨hA, hnf⟩ hj hs hj' hj₂ hd
    have hs' := hs
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs'
    have ha := h𝒜 a hA.proof_node.1
    have h0 : M.step a h ≠ none := fun e => hnf ⟨_, _, a, κ, Reaches.refl _ _, rfl, e⟩
    have hda : Disjoint B (supp a) := by
      obtain ⟨s, hs, hds⟩ := hav
      exact hds.mono_right (supp_subset (Tree.supports_node_act hs))
    obtain ⟨w₂', -, hj₂', -, -⟩ := ha.move h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
    exact ⟨w₂', hj₂', ha.proof_persAct.proof_step_move hW h0 hj hs hj' hj₂ hj₂' hd⟩

end Machine

end SSA
