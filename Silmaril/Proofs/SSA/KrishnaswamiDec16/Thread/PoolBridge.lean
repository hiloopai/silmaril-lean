module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

section Seg

variable {M : Machine 𝔸 S W}

/-- The thread is at another node, or at a result: this is not its step. -/
local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}

theorem proof_along_segD16 (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (htD : t ∈ D₀) :
    Sys.Sim (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem)) (segSys M sem E t)
      (AlongRel sem E t D₀) where
  step v u v' hR hs := by
    obtain ⟨Da, c₀, h, s⟩ := v
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨Da', c₁, h', s'⟩ := v'
    obtain ⟨σ, q, π, hD₀, hK, ⟨c, k, z₀, ht, rfl, rfl, hF₀⟩, -, hπ, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨w, B, w', hj, hst, hj', hdB, rfl, rfl⟩ := (asys_step_iff (M := M)).1 hs
    have hF : FitsAt sem σ (E.part q) ((w, z₀.2) : Part 𝔸 W Fml) := hF₀.fill ht hj
    have hz : supp w ⊆ Da := hK.supp_whole hF
    obtain ⟨e, he, e1, hk⟩ := hF₀.hole_frame (FMap.mem_dom_of_eq_some ht)
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k₀, v₀, κ, rfl⟩ | ⟨k₀, v₀, κ, rfl⟩
    · rw [Tree.cut_bot] at hst
      exact (M.not_step_bot hst).elim
    · rw [Tree.cut_ret] at hst
      exact (M.not_step_ret hst).elim
    · have hc : Supports (↑Da : Set 𝔸)
          (Tree.cut (Tree.node (⟨.inl k₀, v₀⟩ : (thrSigF 𝔸 Fml S).Act) κ)) :=
        Tree.supports_cut (Cfg.supports_thr hK.pool ht).2.1
      rw [Tree.cut_node] at hst hc
      obtain ⟨b, hact, -, rfl⟩ := step_node_iff.1 hst
      have hstep : Step M sem σ (E.part q) t B (supp w ∪ supp (b, w'))
          (σ.setThr t (κ b) (h', k)) :=
        Step.base (z := (w, z₀.2)) (p := (h, k)) ht he ⟨e1 ▸ hj, hk⟩ hact (e1 ▸ hj')
      -- the names that the thread learns are known, or made by the step
      have hNs : supp w ∪ supp (b, w') ⊆ Da ∪ B := by
        obtain ⟨O, hO, hmem, -, -⟩ := hact
        have h1 := hI _ w O hO _ hmem
        rw [Res.supp_mk] at h1
        have ha : supp (⟨k₀, v₀⟩ : S.Act) ⊆ Da := supp_subset (Tree.supports_node_act hc)
        intro a ha'
        rcases Finset.mem_union.1 ha' with h2 | h2
        · exact Finset.mem_union_left _ (hz h2)
        · by_cases haB : a ∈ B
          · exact Finset.mem_union_right _ haB
          · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨h2, haB⟩)) with h3 | h3
            · exact Finset.mem_union_left _ (ha h3)
            · exact Finset.mem_union_left _ (hz h3)
      have hd : Disjoint B (Da ∪ supp ((w, z₀.2) : Part 𝔸 W Fml).1) := by
        rw [Finset.union_eq_left.2 hz]
        exact hdB
      obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Dp) hD₀ hK hπ hd
      have hF' := hF.smul hsem π'
      have hs' := hstep.smul hE hsem π'
      rw [← hN.part π' hπ', eσ, eq] at hF' hs'
      have hent := Cfg.pool_smul_node π' ht
      rw [hπ' t htD, eσ] at hent
      rw [hπ' t htD] at hs'
      refine ⟨(Dp ∪ _ ∪ _, π' • σ.setThr t (κ b) (h', k), π • q),
        ⟨k₀, _, _, _, _, _, _, hent, hF', hs', hd'.mono_right
          (Finset.union_subset_union_left Finset.subset_union_right), rfl, rfl⟩,
        σ.setThr t (κ b) (h', k), q, π',
        hD₀.trans Finset.subset_union_left,
        ⟨hK.env.mono Finset.subset_union_left,
          (hstep.supports hW hK.pool).mono (Finset.coe_subset.2
            (Finset.union_subset Finset.subset_union_left hNs)),
          hK.state.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩,
        ⟨κ b, k, z₀, FMap.val_insert_self _ _ _, rfl, by rw [Cfg.hole_setThr],
          by rw [Cfg.hole_setThr]; exact hF₀⟩, ⟨w', hj'⟩, hπ', by rw [eq]⟩
    · rw [Tree.cut_thr] at hst
      exact (M.not_step_ret hst).elim
  move v u acc v' hR hm := by
    obtain ⟨Da, c₀, h₀, s⟩ := v
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨Da', c₁, h, σ₀', q', z₀'⟩ := v'
    obtain ⟨σ, q, π, hD₀, hK, ⟨c, k, z₀, ht, rfl, rfl, hF₀⟩, ⟨w, hj⟩, hπ, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨Na, w', ⟨N, l, hmE, hmv, hF₀'⟩, hj', hdN, -, rfl, rfl, rfl⟩ :=
      (asys_move_iff (M := M)).1 hm
    replace hmv : Move sem (σ.hole t k) (E.part q) l σ₀' (E.part q') := hmv
    replace hF₀' : FitsAt sem σ₀' (E.part q') z₀' := hF₀'
    replace hj : Join h z₀.1 w := hj
    replace hj' : Join h z₀'.1 w' := hj'
    have hF : FitsAt sem σ (E.part q) ((w, z₀.2) : Part 𝔸 W Fml) := hF₀.fill ht hj
    have hz : supp w ⊆ Da := hK.supp_whole hF
    -- the pool after the move: the hole is filled as before
    have hval : σ₀'.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), ((emp : W), k)) := by
      rw [hmv.pool_eq]
      exact Cfg.hole_val σ t k
    have hhole : (σ₀'.setThr t c (h, k)).hole t k = σ₀' := by
      rw [Cfg.hole_setThr, Cfg.hole, Cfg.setThr_self hval]
    have ht' : (σ₀'.setThr t c (h, k)).pool.val t = some (c, (h, k)) :=
      FMap.val_insert_self _ _ _
    have hmv' : Move sem σ (E.part q) l (σ₀'.setThr t c (h, k)) (E.part q') := by
      have h1 := hmv.setThr (FMap.mem_dom_of_eq_some (Cfg.hole_val σ t k)) c (h, k)
      rwa [Cfg.fill_hole ht] at h1
    have hF' : FitsAt sem (σ₀'.setThr t c (h, k)) (E.part q') ((w', z₀'.2) : Part 𝔸 W Fml) :=
      FitsAt.fill (hhole.symm ▸ hF₀') ht' hj'
    have hd : Disjoint Na (Da ∪ supp ((w, z₀.2) : Part 𝔸 W Fml).1) := by
      rw [Finset.union_eq_left.2 hz]
      exact hdN
    obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Dp) hD₀ hK hπ hd
    have hFr := hF.smul hsem π'
    have hm' := hN.move π' hπ' q Na N l acc q' hmE
    have hmvr := hmv'.smul hsem π'
    have hfit := (Fits.smul hsem π' ⟨_, hF'⟩ : Fits sem _ _)
    rw [← hN.part π' hπ' q, eσ, eq] at hFr
    rw [eq] at hm'
    rw [← hN.part π' hπ' q, ← hN.part π' hπ' q', eσ, eq] at hmvr
    rw [← hN.part π' hπ' q'] at hfit
    have h1 := EMove.mk (mv := fun q B N l q' => E.move q B N l acc q') (D := Dp) hFr hm' hmvr
      hfit (hd'.mono_right (Finset.union_subset_union_left Finset.subset_union_right))
    exact ⟨acc, (_, π' • σ₀'.setThr t c (h, k), π' • q'), h1, id, σ₀'.setThr t c (h, k), q', π',
      hD₀.trans Finset.subset_union_left, hK.made hmE hmv',
      ⟨c, k, z₀', ht', rfl, by rw [hhole], hhole.symm ▸ hF₀'⟩, ⟨w', hj'⟩, hπ', rfl⟩
  bot v u hR hb := by
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨σ, q, π, -, -, ⟨c, k, z₀, ht, hc, -, -⟩, -, hπ, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain rfl := Tree.cut_eq_bot (hc.symm.trans hb)
    have h1 := (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • ((v.2.2.1, k) : Part 𝔸 W Fml))) (Tree.smul_bot π))
    rw [hπ t htD] at h1
    exact ⟨π • (v.2.2.1, k), h1⟩

end Seg

end Pool

end SSA
