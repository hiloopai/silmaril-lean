module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRFrame.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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

theorem ShowsStuckS.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : SafeRetRev M sem D c p) (hs' : SafeRetRev M sem D c' p)
    (h : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsStuckS M sem (fun _ => ∅) D c c' pf := by
  have hW' := part_W1 (Fml := Fml) hW
  intro E _ D₁ q t T o hD hK hSp hF q' hst
  obtain ⟨D', σ', hr, hne, hd⟩ := hst
  -- the start beside `E` with `f`, as in `LeRev.frame`
  obtain ⟨gf, hgf, hK', hF'⟩ : ∃ gf, Join (E.part q) f gf ∧
      Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
      Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
    obtain ⟨z, hF⟩ := hF
    obtain ⟨gf, hgf⟩ := hF.join_of_thr (FMap.val_single_self _ _) hpf
    have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_left _ ha)
    have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_right _ ha)
    have hgf' : supp gf ⊆ D₁ := by
      rw [hW' _ _ _ hgf]
      exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
    refine ⟨gf, hgf, ⟨hK.env.framed hW hsem hK.id hf, hK.id, hK.tbl, hp, hK.tok,
      supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩, z, ?_⟩
    rw [← Cfg.one_setThr T t c p pf o] at hF
    exact (fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hF
  -- down: the pool of `c` with `p` is stuck beside `E` with `f`
  obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := frame_reach_safe (SafeRetRev.mono hs hD) hpf hgf hr
  have hd₁ : (sys M sem (E.framed sem t f)).Dead (D₁', σ₁, q₁) :=
    (unframe_sim_safe (M := M) (sem := sem) (E := E) (t := t) (f := f)).dead
      (R := fun v u => FrRelSafe M sem E t f u v) hR₁ hd
  have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
  have hne₁ : σ₁.pool.dom ≠ ∅ := by
    cases hR₁ with
    | thr ht _ _ _ =>
      exact fun e => absurd (FMap.mem_dom_of_eq_some ht) (by rw [e]; simp)
    | out _ _ _ => exact hne
    | done => exact hne
  obtain ⟨D₂, σ₂, hr₂, hne₂, hd₂⟩ :=
    h (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' q₁ ⟨D₁', σ₁, hr₁, hne₁, hd₁⟩
  -- up: the pool of `c'` with `p · f` is stuck beside `E`
  obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := unframe_reach_safe (SafeRetRev.mono hs' hD) hpf hgf hr₂
  have hd₃ : (sys M sem E).Dead (D₃, σ₃, q₃) :=
    (frame_sim_safe (M := M) (sem := sem) (E := E) (t := t) (f := f)).dead hR₂ hd₂
  have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
  have hne₃ : σ₃.pool.dom ≠ ∅ := by
    cases hR₂ with
    | thr ht _ _ _ =>
      exact fun e => absurd (show _ ∈ (FMap.insert _ _ _).dom from Finset.mem_insert_self _ _)
        (by rw [show (FMap.insert _ _ _).dom = (∅ : Finset 𝔸) from e]; simp)
    | out _ _ _ => exact hne₂
    | done => exact hne₂
  exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃, hne₃, by rw [← e₁, e₂]; exact hd₃⟩

theorem ShowsStuckS.proof_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : ShowsStuckS M sem Sp (D ∪ s) c c' p) : ShowsStuckS M sem Sp D c c' p := by
  intro E _ D₁ q t T o hD hSt hSp hF q' hst
  obtain ⟨D', σ', hr, hne, hd⟩ := hst
  have hK := hSt.known (hc.mono (Finset.coe_subset.2 hD))
  have hK' := hSt.known (hc'.mono (Finset.coe_subset.2 hD))
  have hSt' : Start E (D₁ ∪ s) T t p o q := hSt.mono Finset.subset_union_left
  have hR₀ : MoreRel E D₁ s (D₁, Cfg.one T t c p o, q) (D₁ ∪ s, Cfg.one T t c p o, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₁ ∪ s, Cfg.one T t c p o, q) =
      (D₁.map (1 : FinPerm 𝔸).toEmbedding ∪ s, (1 : FinPerm 𝔸) • Cfg.one T t c p o,
        (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
  -- with `s` known besides, the pool of `c` is stuck at `q'` renamed
  obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := (more_sim hW hE hsem hSt.env s).reach hR₀ hr
  have hd' : (sys M sem E).Dead (D'.map π.toEmbedding ∪ s, π • σ', π • q') :=
    dead_names hW hE hsem
      (Known.reach hW hr' (hSt'.known (hc.mono (Finset.coe_subset.2
        (hD.trans Finset.subset_union_left)))))
      (dead_smul hE hsem hSt.env hπ hd)
  have hne' : (π • σ').pool.dom ≠ ∅ := by
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)
  obtain ⟨D₂, σ₂, hr₂, hne₂, hd₂⟩ :=
    h E (D₁ ∪ s) q t T o (Finset.union_subset_union_left hD) hSt' hSp hF (π • q')
      ⟨_, _, hr', hne', hd'⟩
  -- so is the pool of `c'`, and with `D₁` known
  obtain ⟨⟨Dw, τ⟩, hr₃, -, hw⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c' p o, q))
    ⟨Finset.subset_union_left, rfl⟩ hr₂
  change τ = (σ₂, π • q') at hw
  subst hw
  exact StuckAt.rename hW hE hsem hK' hπ
    ⟨Dw, σ₂, hr₃, hne₂, dead_names hW hE hsem (Known.reach hW hr₃ hK') hd₂⟩

end Pool

end SSA
