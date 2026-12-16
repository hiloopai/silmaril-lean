module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFreshSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem Known.proof_supports_whole
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : Supports (↑D : Set 𝔸) z := fun π hπ => by
  have h1 := hF.smul hsem π
  rw [hK.pool π hπ, ← hK.env.part π hπ, hK.state π hπ] at h1
  exact h1.prod.func hF.prod

theorem proof_fresh_names {D B N s : Finset 𝔸} {π π' : FinPerm 𝔸} {z : Part 𝔸 W Fml}
    (hz : supp z.1 ⊆ D) (hds : Disjoint (D.map π.toEmbedding) s)
    (eD : D.map π'.toEmbedding = D.map π.toEmbedding)
    (hdis : Disjoint (((B ∪ N) \ D).map π'.toEmbedding)
      (D.map π.toEmbedding ∪ s ∪ supp (π' • z).1)) :
    Disjoint ((D ∪ N ∪ supp z.1).map π'.toEmbedding) s := by
  rw [Finset.disjoint_left]
  intro x hx hxs
  rw [FinPerm.mem_map] at hx
  by_cases hyD : π'⁻¹ x ∈ D
  · exact Finset.disjoint_left.1 hds (eD ▸ FinPerm.mem_map.2 hyD) hxs
  · have hyN : π'⁻¹ x ∈ N := by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_union.1 h).resolve_left hyD
      · exact (hyD (hz h)).elim
    exact Finset.disjoint_left.1 hdis
      (FinPerm.mem_map.2 (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hyN, hyD⟩))
      (Finset.mem_union_left _ (Finset.mem_union_right _ hxs))

theorem proof_fresh_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (s : Finset 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem E) (FreshRel E D₀ s) where
  step u v u' hR hs := by
    obtain ⟨hD₀, hK, π, hπ, hds, rfl⟩ := hR
    have hK' := hK.step hW hs
    cases hs with
    | @mk D σ σ' q t B N z hF hs hd =>
      have hz : supp z.1 ⊆ D :=
        supp_subset fun ρ hρ => congrArg Prod.fst (hK.proof_supports_whole hsem hF ρ hρ)
      have hd₁ : Disjoint ((B ∪ N) \ D) (D ∪ supp z.1) := by
        rw [Finset.union_eq_left.2 hz]
        exact Finset.sdiff_disjoint
      obtain ⟨π', hπ', eσ, eq, eD, hdis⟩ := exists_more (s := s) hD₀ hK hπ hd₁
      have hBB : B ⊆ (B ∪ N) \ D := fun b hb => Finset.mem_sdiff.2
        ⟨Finset.mem_union_left _ hb, fun h =>
          Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ h)⟩
      have hd' := hdis.mono_left (Finset.map_subset_map.2 hBB)
      have hF' := hF.smul hsem π'
      have hs' := hs.smul hE hsem π'
      rw [← hN.part π' hπ', eσ, eq] at hF' hs'
      have h1 := EStep.mk (D := D.map π.toEmbedding ∪ s) hF' hs' hd'
      refine ⟨((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q), ?_,
        hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π', hπ',
        proof_fresh_names hz hds eD hdis, rfl⟩
      show EStep M sem E.part (D.map π.toEmbedding ∪ s, π • σ, π • q)
        ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q)
      rw [more_names eD, eq]
      exact h1
  move u v b u' hR hm := by
    obtain ⟨hD₀, hK, π, hπ, hds, rfl⟩ := hR
    have hK' := hK.move hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      have hz : supp z.1 ⊆ D :=
        supp_subset fun ρ hρ => congrArg Prod.fst (hK.proof_supports_whole hsem hF ρ hρ)
      have hd₁ : Disjoint ((B ∪ N) \ D) (D ∪ supp z.1) := by
        rw [Finset.union_eq_left.2 hz]
        exact Finset.sdiff_disjoint
      obtain ⟨π', hπ', eσ, eq, eD, hdis⟩ := exists_more (s := s) hD₀ hK hπ hd₁
      have hBB : B ⊆ (B ∪ N) \ D := fun b hb => Finset.mem_sdiff.2
        ⟨Finset.mem_union_left _ hb, fun h =>
          Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ h)⟩
      have hd' := hdis.mono_left (Finset.map_subset_map.2 hBB)
      have hF' := hF.smul hsem π'
      have hm' := hN.move π' hπ' q B N l b q' hm
      have hmv' := hmv.smul hsem π'
      have hfit' := hfit.smul hsem π'
      rw [← hN.part π' hπ' q, eσ, eq] at hF'
      rw [eq] at hm'
      rw [← hN.part π' hπ' q, ← hN.part π' hπ' q', eσ, eq] at hmv'
      rw [← hN.part π' hπ' q'] at hfit'
      have h1 := EMove.mk (mv := fun q B N l q' => E.move q B N l b q')
        (D := D.map π.toEmbedding ∪ s) hF' hm' hmv' hfit' hd'
      refine ⟨b, ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q'), ?_, id,
        hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π', hπ',
        proof_fresh_names hz hds eD hdis, rfl⟩
      show EMove sem E.part (fun q B N l q' => E.move q B N l b q')
        (D.map π.toEmbedding ∪ s, π • σ, π • q)
        ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q')
      rw [more_names eD]
      exact h1
  bot u v hR hb := by
    obtain ⟨-, -, π, -, -, rfl⟩ := hR
    obtain ⟨t, p, ht⟩ := hb
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem FreshRel.proof_known {D₀ s : Finset 𝔸} (hN : E.Named D₀)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : FreshRel E D₀ s u v) :
    ∃ F : Finset 𝔸, D₀ ⊆ F ∧ Disjoint F s ∧ v.1 = F ∪ s ∧ Known E F v.2.1 v.2.2 := by
  obtain ⟨hD₀, hK, π, hπ, hds, rfl⟩ := h
  have hDF : D₀ ⊆ u.1.map π.toEmbedding := fun a ha =>
    FinPerm.mem_map.2 (by rw [FinPerm.inv_apply_of_fixes (hπ a ha)]; exact hD₀ ha)
  refine ⟨u.1.map π.toEmbedding, hDF, hds, rfl, hN.mono hDF, ?_, ?_⟩
  · rw [Finset.coe_map]
    exact hK.pool.smul π
  · rw [Finset.coe_map]
    exact hK.state.smul π

theorem RenRel.proof_more {D₀ : Finset 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : RenRel E D₀ u v) :
    ∃ v₁, MoreRel E D₀ ∅ u v₁ ∧ v.1 ⊆ v₁.1 ∧ v.2 = v₁.2 := by
  obtain ⟨hD₀, hK, π, hπ, hv, e⟩ := h
  exact ⟨_, ⟨hD₀, hK, π, hπ, rfl⟩, by rw [Finset.union_empty]; exact hv, e⟩

theorem RenRel.proof_of_more {D₀ : Finset 𝔸} {u v v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : MoreRel E D₀ ∅ u v₁) (h1 : v.1 ⊆ v₁.1) (h2 : v.2 = v₁.2) : RenRel E D₀ u v := by
  obtain ⟨hD₀, hK, π, hπ, rfl⟩ := h
  exact ⟨hD₀, hK, π, hπ, by rw [Finset.union_empty] at h1; exact h1, h2⟩

theorem proof_ren_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (sys M sem E) (sys M sem E) (RenRel E D₀) where
  step u v u' hR hs := by
    obtain ⟨v₁, hm, h1, h2⟩ := hR.proof_more
    obtain ⟨v₁', hs₁, hm'⟩ := (more_sim (M := M) hW hE hsem hN ∅).step u v₁ u' hm hs
    obtain ⟨v', hs', hf⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step v₁ v v₁' ⟨h1, h2⟩ hs₁
    exact ⟨v', hs', RenRel.proof_of_more hm' hf.1 hf.2⟩
  move u v b u' hR hs := by
    obtain ⟨v₁, hm, h1, h2⟩ := hR.proof_more
    obtain ⟨b₁, v₁', hs₁, hb₁, hm'⟩ := (more_sim (M := M) hW hE hsem hN ∅).move u v₁ b u' hm hs
    obtain ⟨b₂, v', hs', hb₂, hf⟩ :=
      (fewer_sim (M := M) (sem := sem) (E := E)).move v₁ v b₁ v₁' ⟨h1, h2⟩ hs₁
    exact ⟨b₂, v', hs', fun h => hb₂ (hb₁ h), RenRel.proof_of_more hm' hf.1 hf.2⟩
  bot u v hR hb := by
    obtain ⟨v₁, hm, h1, h2⟩ := hR.proof_more
    exact (fewer_sim (M := M) (sem := sem) (E := E)).bot v₁ v ⟨h1, h2⟩
      ((more_sim (M := M) hW hE hsem hN ∅).bot u v₁ hm hb)

theorem PoolLe.proof_of_isim_ren (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hK' : Known E D σ' q)
    (hq : ∀ n u v, R n u v → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2 = π • u.2.2 ∧
      (u.2.1.pool.dom = ∅ → v.2.1 = π • u.2.1))
    {n : ℕ} (hR : R n (D, σ, q) (D, σ', q)) : PoolLe M sem E D σ σ' q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨hemp, Df, hr⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.reach hR hr
    obtain ⟨π, hπ, e₁, e₂⟩ := hq _ _ _ hR'
    obtain rfl : q₂ = π • q' := e₁
    obtain rfl : σ₂ = π • σf := e₂ hemp
    exact Ends.rename hE hsem hK' hπ
      ⟨by rw [Cfg.smul_pool, FMap.smul_dom, hemp, Finset.map_empty], D₂, hv⟩
  · rintro q' ⟨Df, σf, hr⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.reach hR hr
    obtain ⟨π, hπ, e₁, -⟩ := hq _ _ _ hR'
    obtain rfl : q₂ = π • q' := e₁
    exact Covers.rename hE hsem hK' hπ ⟨D₂, σ₂, hv⟩
  · rintro q' ⟨Df, σf, hr, hd⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.reach hR hr
    obtain ⟨π, hπ, e₁, -⟩ := hq _ _ _ hR'
    obtain rfl : q₂ = π • q' := e₁
    exact DivAt.rename hE hsem hK' hπ ⟨D₂, σ₂, hv, h.div hR' hd⟩
  · exact fun hi => h.inf hR hi

end Pool

end SSA
