module

public import Silmaril.SSA.Krishnaswami.Run.Frame.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Frame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Sets

variable {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α]

theorem proof_supports_set {s : Set 𝔸} {A : Set α}
    (h : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ p ∈ A, π • p ∈ A) : Supports s A := by
  intro π hπ
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hinv : ∀ a ∈ s, π⁻¹ a = a := fun a ha => by
    have := hπ a ha
    conv_lhs => rw [← this]
    exact FinPerm.inv_apply_self π a
  constructor
  · intro hp
    have := h π hπ _ hp
    rwa [smul_inv_smul] at this
  · intro hp
    exact h π⁻¹ hinv p hp

theorem _root_.SSA.Nom.Supports.proof_smul_mem {s : Set 𝔸} {A : Set α} (h : Supports s A) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ s, π a = a) {p : α} (hp : p ∈ A) : π • p ∈ A := by
  have := Set.smul_mem_smul_set (a := π) hp
  rwa [h π hπ] at this

end Sets

namespace SepAlg

variable {W : Type*} [SepAlg W] {X : Type*}

theorem proof_join_assoc' {h f g fg w : W} (h1 : Join h fg w) (h2 : Join f g fg) :
    ∃ hf, Join h f hf ∧ Join hf g w := by
  obtain ⟨fh, h3, h4⟩ := join_assoc (join_comm h2) (join_comm h1)
  exact ⟨fh, join_comm h3, join_comm h4⟩

end SepAlg

theorem proof_supports_starPost {𝔸 : Type*} {W X : Type*} [NomSepAlg 𝔸 W] [MulAction (FinPerm 𝔸) X]
    {sQ sF : Set 𝔸} {Q : Set (X × W)} {F : Set W} (hQ : Supports sQ Q) (hF : Supports sF F) :
    Supports (sQ ∪ sF) (SepAlg.starPost Q F) := by
  refine proof_supports_set fun π hπ p hp => ?_
  obtain ⟨h, f, hm, hf, hj⟩ := hp
  exact ⟨π • h, π • f, Supports.proof_smul_mem hQ (fun a ha => hπ a (Or.inl ha)) hm,
    Supports.proof_smul_mem hF (fun a ha => hπ a (Or.inr ha)) hf, NomSepAlg.join_smul π hj⟩

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem Triple.proof_frame {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F) (hT : M.Triple c P Q) :
    M.Triple c (SepAlg.star P F) (SepAlg.starPost Q F) := by
  rintro hf ⟨h, f, hh, hfF, hjhf⟩ g w hj
  obtain ⟨fg, hjfg, hjw⟩ := SepAlg.join_assoc hjhf hj
  obtain ⟨hnf, hex⟩ := hT h hh fg w hjw
  refine ⟨hnf, fun B x w' hx => ?_⟩
  obtain ⟨B₁, x₁, h', w₁, heq, hB₁, ⟨s₁, hs₁, hd₁⟩, hj', hm⟩ := hex B x w' hx
  have hsup : Supports (↑(sQ ∩ s₁) : Set 𝔸) Q := Supports.inter hQ hs₁
  -- move the private names off `g`, `𝒬` and `F`, fixing the outcome, the frame and `𝒬`
  obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_perm B₁
    ((supp (x₁, w₁) \ B₁) ∪ supp fg ∪ (sQ ∩ s₁)) (supp g ∪ sQ ∪ sF)
    (Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨Finset.disjoint_sdiff, hB₁⟩, hd₁.mono_right Finset.inter_subset_right⟩)
  have hρo : ρ • Res.mk B₁ (x₁, w₁) = Res.mk B₁ (x₁, w₁) :=
    smul_eq_of_fixes_supp fun a ha => hρfix a (by
      rw [Res.supp_mk] at ha
      simp [ha])
  have hρfg : ρ • fg = fg := smul_eq_of_fixes_supp fun a ha => hρfix a (by simp [ha])
  have hmem : (ρ • x₁, ρ • h') ∈ Q :=
    Supports.proof_smul_mem hsup (fun a ha => hρfix a (by simp [Finset.mem_coe.1 ha])) hm
  have hj'' := NomSepAlg.join_smul ρ hj'
  rw [hρfg] at hj''
  obtain ⟨hf', hj1, hj2⟩ := SepAlg.proof_join_assoc' hj'' hjfg
  refine ⟨B₁.map ρ.toEmbedding, ρ • x₁, hf', ρ • w₁, ?_,
    hρD.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
    ⟨sQ ∪ sF, ?_, hρD.mono_right (Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)⟩,
    hj2, ⟨ρ • h', f, hmem, hfF, hj1⟩⟩
  · rw [heq, ← hρo]
    rfl
  · rw [Finset.coe_union]
    exact proof_supports_starPost hQ hF

theorem TripleTotal.proof_frame {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F) (hT : M.TripleTotal c P Q) :
    M.TripleTotal c (SepAlg.star P F) (SepAlg.starPost Q F) := by
  refine ⟨hT.1.proof_frame hQ hF, ?_⟩
  rintro hf ⟨h, f, hh, hfF, hjhf⟩ g w hj
  obtain ⟨fg, hjfg, hjw⟩ := SepAlg.join_assoc hjhf hj
  exact hT.2 h hh fg w hjw

end Machine

end SSA
