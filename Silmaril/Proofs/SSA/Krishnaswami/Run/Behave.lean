module

public import Silmaril.SSA.Krishnaswami.Run.Behave.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Behave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem _root_.SSA.Nom.Res.proof_eq_of_mk_eq_mk_empty {Z : Type*} [Nominal 𝔸 Z] {B : Finset 𝔸}
    {p p' : Z} (h : Res.mk B p = Res.mk ∅ p') : p = p' ∧ Disjoint B (supp p) := by
  obtain ⟨π, h1, h2⟩ := Res.mk_eq_mk.1 h
  have hB : ∀ a ∈ supp p, a ∉ B := fun a ha hB => by
    have := (h2 a ha).2.1 hB
    simp at this
  refine ⟨?_, Finset.disjoint_left.2 fun a ha hp => hB a hp ha⟩
  have h1' : π • p = p' := h1
  rw [← h1']
  exact (smul_eq_of_fixes_supp fun a ha => (h2 a ha).1 (hB a ha)).symm

theorem proof_nb_rep (hW1 : NomSepAlg.W1 𝔸 W) {D₀ B B₁ : Finset 𝔸} {x x₁ : X} {w' w₁ h g h₁ : W}
    (heq : Res.mk B (x, w') = Res.mk B₁ (x₁, w₁)) (hB : Disjoint B (D₀ ∪ supp h ∪ supp g))
    (hB₁ : Disjoint B₁ (D₀ ∪ supp h ∪ supp g)) (hj : SepAlg.Join h₁ g w₁)
    (hs : supp (x₁, h₁) ⊆ D₀ ∪ supp h ∪ B₁) :
    ∃ h', SepAlg.Join h' g w' ∧ supp (x, h') ⊆ D₀ ∪ supp h ∪ B := by
  obtain ⟨π, hπ, hfix, -, hiff⟩ := Res.exists_perm_of_mk_eq heq.symm _ hB₁ hB
  have e1 : π • x₁ = x := congrArg Prod.fst hπ
  have e2 : π • w₁ = w' := congrArg Prod.snd hπ
  have hg : π • g = g := smul_eq_of_fixes_supp fun a ha => hfix a (by simp [ha])
  refine ⟨π • h₁, ?_, ?_⟩
  · have := NomSepAlg.join_smul π hj
    rwa [hg, e2] at this
  · intro a ha
    have ha' : π⁻¹ a ∈ supp (x₁, h₁) := by
      rw [← mem_supp_smul]
      rw [← e1] at ha
      exact ha
    have hb := hs ha'
    have hπa : π (π⁻¹ a) = a := FinPerm.apply_inv_self π a
    simp only [Finset.mem_union] at hb ⊢
    rcases hb with hb | hb
    · have hfa : π (π⁻¹ a) = π⁻¹ a := hfix _ (by simp only [Finset.mem_union]; tauto)
      rw [hπa] at hfa
      rw [hfa]
      exact Or.inl hb
    · have hmem : π⁻¹ a ∈ supp (x₁, w₁) := by
        rw [supp_prod] at ha' ⊢
        rw [hW1 _ _ _ hj]
        simp only [Finset.mem_union] at ha' ⊢
        tauto
      have := (hiff _ hmem).1 hb
      rw [hπa] at this
      exact Or.inr this

theorem OneOut.proof_congr {c c' : Tree S.R X} {w : W} (h : M.out c w = M.out c' w)
    (hc : M.OneOut c w) : M.OneOut c' w := by
  obtain ⟨hF, hrest⟩ := out_eq_iff.1 h
  obtain ⟨hnf, hc⟩ := hc
  obtain ⟨hE, hD⟩ := hrest hnf
  refine ⟨fun hf => hnf (hF.2 hf), ?_⟩
  rcases hc with ⟨h1, h2⟩ | ⟨o, h1, h2, h3⟩
  · exact Or.inl ⟨hD.1 h1, fun o ho => h2 o ((hE o).2 ho)⟩
  · exact Or.inr ⟨o, (hE o).1 h1, fun hd => h2 (hD.2 hd), fun o' ho' => h3 o' ((hE o').2 ho')⟩

theorem RoOut.proof_congr {c c' : Tree S.R X} {w : W} (h : M.out c w = M.out c' w)
    (hc : M.RoOut c w) : M.RoOut c' w := by
  obtain ⟨hF, hrest⟩ := out_eq_iff.1 h
  obtain ⟨hnf, hc⟩ := hc
  obtain ⟨hE, hD⟩ := hrest hnf
  refine ⟨fun hf => hnf (hF.2 hf), ?_⟩
  rcases hc with ⟨h1, h2⟩ | ⟨x, h1, h2, h3⟩
  · exact Or.inl ⟨hD.1 h1, fun o ho => h2 o ((hE o).2 ho)⟩
  · exact Or.inr ⟨x, (hE _).1 h1, fun hd => h2 (hD.2 hd), fun o' ho' => h3 o' ((hE o').2 ho')⟩

theorem Nb.proof_of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c c' : Tree S.R X} {P : Set W} (h : M.Nb D₀ c P) (hA : M.Agree c c' P) :
    M.Nb D₀ c' P := by
  intro h₀ hh g w hj
  obtain ⟨hnf, hne, hcl⟩ := h h₀ hh g w hj
  obtain ⟨hF, hrest⟩ := out_eq_iff.1 (hA h₀ hh g w hj)
  obtain ⟨hEx, hD⟩ := hrest hnf
  refine ⟨fun hf => hnf (hF.2 hf), ?_, ?_⟩
  · rcases hne with h1 | ⟨o, ho⟩
    · exact Or.inl (hD.1 h1)
    · exact Or.inr ⟨o, (hEx o).1 ho⟩
  · intro B x w' hex hB
    obtain ⟨B₀, x₀, w₀, hx₀, heq⟩ := (hEx _).2 ⟨B, x, w', hex, rfl⟩
    obtain ⟨B₁, x₁, w₁, hx₁, heq₁, hdis⟩ :=
      hx₀.exists_rep_disjoint hE (D₀ ∪ supp h₀ ∪ supp g)
    obtain ⟨h₁, hj₁, hs₁⟩ := hcl B₁ x₁ w₁ hx₁ hdis
    exact proof_nb_rep hW1 (heq.trans heq₁) hB hdis hj₁ hs₁

theorem Nb.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    (h : M.Nb D₀ c P) (F : Set W) : M.Nb D₀ c (SepAlg.star P F) := by
  rintro h₀ ⟨h₁, f, hh, -, hjhf⟩ g w hj
  obtain ⟨fg, hjfg, hjw⟩ := SepAlg.join_assoc hjhf hj
  obtain ⟨hnf, hne, hcl⟩ := h h₁ hh fg w hjw
  have s0 : supp (𝔸 := 𝔸) h₀ = supp h₁ ∪ supp f := hW1 _ _ _ hjhf
  have sfg : supp (𝔸 := 𝔸) fg = supp f ∪ supp g := hW1 _ _ _ hjfg
  refine ⟨hnf, hne, fun B x w' hex hB => ?_⟩
  obtain ⟨h', hj', hs'⟩ := hcl B x w' hex (hB.mono_right (by
    rw [s0, sfg]; intro a; simp only [Finset.mem_union]; tauto))
  obtain ⟨hf, hj1, hj2⟩ := SepAlg.join_assoc' hj' hjfg
  refine ⟨hf, hj2, ?_⟩
  rw [supp_prod] at hs' ⊢
  rw [hW1 _ _ _ hj1, s0]
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  rcases ha with ha | ha | ha
  · have := hs' (Finset.mem_union_left _ ha)
    simp only [Finset.mem_union] at this
    tauto
  · have := hs' (Finset.mem_union_right _ ha)
    simp only [Finset.mem_union] at this
    tauto
  · tauto

end Machine

end SSA
