module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForget.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_mul_smul_of_fixes_map {α : Type*} [MulAction (FinPerm 𝔸) α] {D : Finset 𝔸} {x : α}
    (hx : Supports (↑D : Set 𝔸) x) {π ρ : FinPerm 𝔸}
    (hρ : ∀ a ∈ D.map π.toEmbedding, ρ a = a) : (ρ * π) • x = π • x := by
  have h1 : (π⁻¹ * ρ * π) • x = x := hx _ fun a ha => by
    have h2 : ρ (π a) = π a := hρ (π a) (by
      rw [FinPerm.mem_map, FinPerm.inv_apply_self]
      exact Finset.mem_coe.1 ha)
    rw [FinPerm.mul_apply, FinPerm.mul_apply, h2, FinPerm.inv_apply_self]
  calc (ρ * π) • x = π • ((π⁻¹ * ρ * π) • x) := by
        rw [← mul_smul, mul_assoc, mul_inv_cancel_left]
    _ = π • x := by rw [h1]

section Sims

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_fewer_sim :
    Sys.Sim (sys M sem E) (sys M sem E) (fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) where
  step u v u' hR hs := by
    obtain ⟨D₀, τ⟩ := v
    obtain ⟨hsub, rfl⟩ := hR
    cases hs with
    | @mk D σ σ' q t B N z hF hs hd =>
      exact ⟨(D₀ ∪ N ∪ supp z.1, σ', q),
        EStep.mk hF hs (hd.mono_right (Finset.union_subset_union_left hsub)),
        Finset.union_subset_union_left (Finset.union_subset_union_left hsub), rfl⟩
  move u v b u' hR hm := by
    obtain ⟨D₀, τ⟩ := v
    obtain ⟨hsub, rfl⟩ := hR
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      exact ⟨b, (D₀ ∪ N ∪ supp z.1, σ', q'),
        EMove.mk hF hm hmv hfit (hd.mono_right (Finset.union_subset_union_left hsub)), id,
        Finset.union_subset_union_left (Finset.union_subset_union_left hsub), rfl⟩
  bot u v hR hb := by
    obtain ⟨-, h⟩ := hR
    show v.2.1.AtBot
    rw [h]
    exact hb

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_exists_more {D₀ D s B : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml}
    {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ D) (hK : Known E D σ q) (hπ : ∀ a ∈ D₀, π a = a)
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ D₀, π' a = a) ∧ π' • σ = π • σ ∧ π' • q = π • q ∧
      D.map π'.toEmbedding = D.map π.toEmbedding ∧
      Disjoint (B.map π'.toEmbedding) (D.map π.toEmbedding ∪ s ∪ supp (π' • z).1) := by
  have hdπ : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
    rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
    exact (Finset.disjoint_map _).2 hd
  obtain ⟨ρ, hρ, hρs⟩ := exists_fresh_perm (B.map π.toEmbedding)
    (D.map π.toEmbedding ∪ supp (π • z).1) s hdπ
  have hρD : ∀ a ∈ D.map π.toEmbedding, ρ a = a := fun a ha => hρ a (Finset.mem_union_left _ ha)
  have ez : supp (𝔸 := 𝔸) ((ρ * π) • z).1 = supp (π • z).1 := by
    rw [show ((ρ * π) • z).1 = ρ • (π • z).1 by rw [mul_smul]; rfl, ← map_supp]
    exact FinPerm.map_eq_of_fixes fun a ha => hρ a (Finset.mem_union_right _ ha)
  have hF₁ : Disjoint ((B.map π.toEmbedding).map ρ.toEmbedding)
      (D.map π.toEmbedding ∪ supp (π • z).1) := by
    have := (Finset.disjoint_map ρ.toEmbedding).2 hdπ
    rwa [FinPerm.map_eq_of_fixes (B := D.map π.toEmbedding ∪ supp (π • z).1) hρ] at this
  refine ⟨ρ * π, fun a ha => ?_, proof_mul_smul_of_fixes_map hK.pool hρD,
    proof_mul_smul_of_fixes_map hK.state hρD, ?_, ?_⟩
  · rw [FinPerm.mul_apply, hπ a ha]
    refine hρD a (FinPerm.mem_map.2 ?_)
    rw [FinPerm.inv_apply_of_fixes (hπ a ha)]
    exact hD₀ ha
  · rw [map_mul_perm]
    exact FinPerm.map_eq_of_fixes hρD
  · rw [map_mul_perm, ez]
    exact Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨hF₁.mono_right Finset.subset_union_left, hρs⟩, hF₁.mono_right Finset.subset_union_right⟩

theorem proof_more_names {D N s : Finset 𝔸} {π π' : FinPerm 𝔸} {z : Part 𝔸 W Fml}
    (eD : D.map π'.toEmbedding = D.map π.toEmbedding) :
    (D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s =
      D.map π.toEmbedding ∪ s ∪ N.map π'.toEmbedding ∪ supp (π' • z).1 := by
  rw [Finset.map_union, Finset.map_union, map_supp, eD,
    show (π' • z).1 = π' • z.1 from rfl]
  ext a
  simp only [Finset.mem_union]
  tauto

theorem proof_more_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (s : Finset 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem E) (MoreRel E D₀ s) where
  step u v u' hR hs := by
    obtain ⟨hD₀, hK, π, hπ, rfl⟩ := hR
    have hK' := hK.step hW hs
    cases hs with
    | @mk D σ σ' q t B N z hF hs hd =>
      obtain ⟨π', hπ', eσ, eq, eD, hd'⟩ := proof_exists_more (s := s) hD₀ hK hπ hd
      have hF' := hF.smul hsem π'
      have hs' := hs.smul hE hsem π'
      rw [← hN.part π' hπ', eσ, eq] at hF' hs'
      have h1 := EStep.mk (D := D.map π.toEmbedding ∪ s) hF' hs' hd'
      refine ⟨((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q), ?_,
        hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π', hπ', rfl⟩
      show EStep M sem E.part (D.map π.toEmbedding ∪ s, π • σ, π • q)
        ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q)
      rw [proof_more_names eD, eq]
      exact h1
  move u v b u' hR hm := by
    obtain ⟨hD₀, hK, π, hπ, rfl⟩ := hR
    have hK' := hK.move hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      obtain ⟨π', hπ', eσ, eq, eD, hd'⟩ := proof_exists_more (s := s) hD₀ hK hπ hd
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
        hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π', hπ', rfl⟩
      show EMove sem E.part (fun q B N l q' => E.move q B N l b q')
        (D.map π.toEmbedding ∪ s, π • σ, π • q)
        ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', π' • q')
      rw [proof_more_names eD]
      exact h1
  bot u v hR hb := by
    obtain ⟨-, -, π, -, rfl⟩ := hR
    obtain ⟨t, p, ht⟩ := hb
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem Ends.proof_rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {π : FinPerm 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}
    (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a)
    (h : Ends M sem E D σ q (π • σ') (π • q')) : Ends M sem E D σ q σ' q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  have h1 := h.smul hE hsem hK.env hπ'
  rwa [FinPerm.map_eq_of_fixes hπ', hK.pool π⁻¹ hπ', hK.state π⁻¹ hπ', inv_smul_smul,
    inv_smul_smul] at h1

end Sims

theorem ShowsLeS.proof_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : ShowsLeS M sem Sp (D ∪ s) c c' p) : ShowsLeS M sem Sp D c c' p := by
  -- the start of the run with `s` known besides
  have start : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Known E D₁ (Cfg.one T t c p o) q ∧ Known E D₁ (Cfg.one T t c' p o) q ∧
      MoreRel E D₁ s (D₁, Cfg.one T t c p o, q) (D₁ ∪ s, Cfg.one T t c p o, q) ∧
      D ∪ s ⊆ D₁ ∪ s ∧ Start E (D₁ ∪ s) T t p o q := by
    intro E _ D₁ q t T o hD hSt
    have hK := hSt.known (hc.mono (Finset.coe_subset.2 hD))
    refine ⟨hK, hSt.known (hc'.mono (Finset.coe_subset.2 hD)),
      ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩,
      Finset.union_subset_union_left hD, hSt.mono Finset.subset_union_left⟩
    show (D₁ ∪ s, Cfg.one T t c p o, q) =
      (D₁.map (1 : FinPerm 𝔸).toEmbedding ∪ s, (1 : FinPerm 𝔸) • Cfg.one T t c p o,
        (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
  refine ⟨fun E _ D₁ q t T o hD hSt hSp hF σ' q' hs => ?_, fun E _ D₁ q t T o hD hSt hSp hF q' hs => ?_,
    fun E _ D₁ q t T o hD hSt hSp hF q' hs => ?_, fun E _ D₁ q t T o hD hSt hSp hF hs => ?_⟩
  · obtain ⟨hK, hK', hR₀, hsub, hSt'⟩ := start E D₁ q t T o hD hSt
    obtain ⟨he, D', hr⟩ := hs
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := (proof_more_sim hW hE hsem hSt.env s).reach hR₀ hr
    have h1 : Ends M sem E (D₁ ∪ s) (Cfg.one T t c p o) q (π • σ') (π • q') :=
      ⟨by rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty], _, hr'⟩
    obtain ⟨he₂, D₂, hr₂⟩ := h.ends E (D₁ ∪ s) q t T o hsub hSt' hSp hF _ _ h1
    obtain ⟨⟨Dw, τ⟩, hr₃, -, hw⟩ := (proof_fewer_sim (M := M) (sem := sem) (E := E)).reach
      (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c' p o, q))
      ⟨Finset.subset_union_left, rfl⟩ hr₂
    change τ = (π • σ', π • q') at hw
    subst hw
    exact Ends.proof_rename hE hsem hK' hπ ⟨he₂, Dw, hr₃⟩
  · obtain ⟨hK, hK', hR₀, hsub, hSt'⟩ := start E D₁ q t T o hD hSt
    obtain ⟨D', σ', hr⟩ := hs
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := (proof_more_sim hW hE hsem hSt.env s).reach hR₀ hr
    obtain ⟨D₂, σ₂, hr₂⟩ := h.covers E (D₁ ∪ s) q t T o hsub hSt' hSp hF (π • q') ⟨_, _, hr'⟩
    obtain ⟨⟨Dw, τ⟩, hr₃, -, hw⟩ := (proof_fewer_sim (M := M) (sem := sem) (E := E)).reach
      (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c' p o, q))
      ⟨Finset.subset_union_left, rfl⟩ hr₂
    change τ = (σ₂, π • q') at hw
    subst hw
    exact Covers.rename hE hsem hK' hπ ⟨Dw, σ₂, hr₃⟩
  · obtain ⟨hK, hK', hR₀, hsub, hSt'⟩ := start E D₁ q t T o hD hSt
    obtain ⟨D', σ', hr, hd⟩ := hs
    obtain ⟨v', hr', hR'⟩ := (proof_more_sim hW hE hsem hSt.env s).reach hR₀ hr
    have hd' := (proof_more_sim hW hE hsem hSt.env s).div hR' hd
    obtain ⟨-, -, π, hπ, rfl⟩ := hR'
    obtain ⟨D₂, σ₂, hr₂, hd₂⟩ :=
      h.divAt E (D₁ ∪ s) q t T o hsub hSt' hSp hF (π • q') ⟨_, _, hr', hd'⟩
    obtain ⟨⟨Dw, τ⟩, hr₃, hRw⟩ := (proof_fewer_sim (M := M) (sem := sem) (E := E)).reach
      (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c' p o, q))
      ⟨Finset.subset_union_left, rfl⟩ hr₂
    have hd₃ := (proof_fewer_sim (M := M) (sem := sem) (E := E)).div hRw hd₂
    obtain ⟨-, hw⟩ := hRw
    change τ = (σ₂, π • q') at hw
    subst hw
    exact DivAt.rename hE hsem hK' hπ ⟨Dw, σ₂, hr₃, hd₃⟩
  · obtain ⟨hK, hK', hR₀, hsub, hSt'⟩ := start E D₁ q t T o hD hSt
    have h1 := (proof_more_sim hW hE hsem hSt.env s).inf hR₀ hs
    have h2 := h.infs E (D₁ ∪ s) q t T o hsub hSt' hSp hF h1
    exact (proof_fewer_sim (M := M) (sem := sem) (E := E)).inf
      (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c' p o, q))
      ⟨Finset.subset_union_left, rfl⟩ h2

end Pool

end SSA
