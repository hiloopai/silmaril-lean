module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBaseA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrBase.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrBaseOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrBaseOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hstv hJ
    ho hkp ho'
  subst hP
  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr hl hb, hacc⟩) hMv hF hB
  cases hl
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  cases hb with
  | mk hbs hprod =>
  cases hMv with
  | quiet hgq =>
  have hbs0 := hbs
  cases hbs with
  | ret hs =>
    exfalso
    rename_i s y p
    have := congrArg (fun m => m.val s) ho
    simp [Cfg.putOut, FMap.empty] at this
  | base hs hnf hjw hact hjw' hdv hbN =>
  rename_i s k v κ p g₀ w b w' h'
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hW := H.back.w1
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hρ : ρ.pool ≠ FMap.empty := fun h => by
    have h1 := congrArg (fun m : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml) => m.val s) h
    simp only [hs, FMap.empty] at h1
    cases h1
  obtain ⟨-, hI⟩ := hat.ftb_inv hρ
  -- the names of the real state
  obtain ⟨sN, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hsρ : Supports (↑sN : Set 𝔸) ρ := fun π hπ => congrArg Prod.fst (hsq π hπ)
  have hso : Supports (↑sN : Set 𝔸) o := fun π hπ => congrArg (fun y => y.2.2) (hsq π hπ)
  have hBD : Disjoint B D := hB.mono_right Finset.subset_union_left
  -- the renaming after: the names made are moved off the lazy side and off the bindings to come
  set U : Finset 𝔸 := (pre.map Prod.fst).toFinset ∪ (pre.map Prod.snd).toFinset with hU
  obtain ⟨ξ, hξF, hξB⟩ := exists_fresh_perm (B.map θ.toEmbedding) (D.map θ.toEmbedding)
    (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ U) (by rw [Finset.disjoint_map]; exact hBD)
  set θ' : FinPerm 𝔸 := ξ * θ with hθ'
  have hag : ∀ a ∈ D, θ' a = θ a := fun a ha => by
    rw [hθ', FinPerm.mul_apply]
    exact hξF _ (Finset.mem_map_of_mem _ ha)
  have hB' : Disjoint (B.map θ'.toEmbedding) (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ U) := by
    have e : B.map θ'.toEmbedding = (B.map θ.toEmbedding).map ξ.toEmbedding := by
      rw [Finset.map_map]; rfl
    rw [e]; exact hξB
  have hat' := fwdAt_reperm hat hag
  set π := bdPerm pre with hπ
  set μ : FinPerm 𝔸 := π⁻¹ * θ' with hμ
  have hπμ : π * μ = θ' := by rw [hμ, mul_inv_cancel_left]
  have hBU : ∀ a ∈ B, θ' a ∉ U := fun a ha h =>
    Finset.disjoint_left.1 hB' (Finset.mem_map_of_mem _ ha) (Finset.mem_union_right _ h)
  have hπfix : ∀ a ∈ B, π (θ' a) = θ' a := fun a ha => by
    refine bdPerm_apply_of (fun c hc e => hBU a ha ?_) (fun c hc e => hBU a ha ?_)
    · rw [← e]; exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hc))
    · rw [← e]; exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hc))
  have hμB : ∀ a ∈ B, μ a = θ' a := fun a ha => by
    rw [hμ, FinPerm.mul_apply]
    exact FinPerm.inv_apply_of_fixes (hπfix a ha)
  have hBμ : B.map μ.toEmbedding = B.map θ'.toEmbedding := by
    ext c
    simp only [Finset.mem_map, FinPerm.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, (hμB a ha).symm.trans h⟩,
      fun ⟨a, ha, h⟩ => ⟨a, ha, (hμB a ha).trans h⟩⟩
  set Bl : Finset 𝔸 := B.map θ'.toEmbedding with hBl
  -- the thread in the lazy rest
  have hrest' := hat'.rest
  have hxpool : x.pool.pool = (μ • ρ).pool := by
    have h1 : θ' • ρ.pool = π • x.pool.pool := hrest'.pool
    rw [Cfg.smul_pool, hμ, mul_smul, h1, inv_smul_smul]
  have hxs : x.pool.pool.val (μ s) =
      some (Tree.node ⟨.inl k, μ • v⟩ (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  have hprodOk : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hseenPool : Supports (↑x.seen : Set 𝔸) x.pool := hI.seenPool
  -- the frame of the thread in the whole of the lazy side
  obtain ⟨Tq, hTq, hjTq⟩ := Cfg.take_env hFl.prod
  obtain ⟨Fr, hFr, hjFr⟩ := Cfg.take_thr hprodOk hxs
  have hj2 : Join x.prod.1 Tq.1 zl.1 := hjTq.1
  obtain ⟨Φ, hΦ, hpΦ⟩ := join_assoc hjFr.1 hj2
  -- the real action, renamed, and moved to the lazy frame
  obtain ⟨O, hO, hmem, hBsub, hBw⟩ := Machine.ActStep.smul H.back.equiv μ hact
  have hnfμ : M.step ⟨k, μ • v⟩ (μ • p).1 ≠ none := by
    have h1 : M.step ⟨k, μ • v⟩ (μ • p.1) = (M.step ⟨k, v⟩ p.1).map fun O => (μ • ·) '' O :=
      H.back.equiv μ ⟨k, v⟩ p.1
    intro h2
    rw [show (μ • p).1 = μ • p.1 from rfl, h1, Option.map_eq_none_iff] at h2
    exact hnf h2
  have hdvμ : Disjoint (B.map μ.toEmbedding) (supp (𝔸 := 𝔸) (μ • v)) := by
    rw [← map_supp]; exact (Finset.disjoint_map _).2 hdv
  have hBzl : Disjoint (B.map μ.toEmbedding) (supp (𝔸 := 𝔸) zl.1) := by
    rw [hBμ]; exact hB'.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  have hBΦ : Disjoint (B.map μ.toEmbedding) (supp (𝔸 := 𝔸) Φ) :=
    hBzl.mono_right (by rw [hW _ _ _ hpΦ]; exact Finset.subset_union_right)
  have hjwμ := NomSepAlg.join_smul μ hjw
  have hjw'μ := NomSepAlg.join_smul μ hjw'
  have hda : Disjoint (B.map μ.toEmbedding) (supp (𝔸 := 𝔸) (⟨k, μ • v⟩ : S.Act)) := by
    rw [ActSig.supp_act]; exact hdvμ
  obtain ⟨w₂', O₂, hjw₂, hO₂, hmem₂⟩ :=
    (H.back.loc ⟨k, μ • v⟩).move hnfμ hjwμ hO hmem hBsub hda hBw hjw'μ hpΦ hBΦ
  have hBsub₂ : B.map μ.toEmbedding ⊆ supp (𝔸 := 𝔸) (μ • b, w₂') := by
    intro a ha
    have h1 := hBsub ha
    rw [supp_prod] at h1 ⊢
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ ?_
      rw [hW _ _ _ hjw₂]
      rw [hW _ _ _ hjw'μ] at h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exfalso
        refine Finset.disjoint_left.1 hBw ha ?_
        rw [hW _ _ _ hjwμ]
        exact Finset.mem_union_right _ h1
  have hactl : M.ActStep ⟨k, μ • v⟩ zl.1 Bl (μ • b) w₂' := by
    rw [← hBμ]; exact ⟨O₂, hO₂, hmem₂, hBsub₂, hBzl⟩
  -- the names that the lazy thread learns are seen, or made
  obtain ⟨O₃, hO₃, hmem₃⟩ := (H.back.pers ⟨k, μ • v⟩).move hnfμ hjwμ hO hmem hBsub hda hBw
    hjw'μ (join_emp _) (join_emp _) (by rw [supp_emp]; exact Finset.disjoint_empty_right _)
  have hni := H.back.noInv _ _ O₃ hO₃ _ hmem₃
  rw [Res.supp_mk, ActSig.supp_act] at hni
  obtain ⟨-, hc, hpS⟩ := Cfg.supports_thr hseenPool hxs
  have hvS : supp (𝔸 := 𝔸) (μ • v) ⊆ x.seen :=
    supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hc)
  have hp1S : supp (𝔸 := 𝔸) (μ • p).1 ⊆ x.seen := fun a ha =>
    hpS (by rw [show μ • p = ((μ • p).1, (μ • p).2) from rfl, supp_prod]
            exact Finset.mem_union_left _ ha)
  set Nl : Finset 𝔸 := supp (𝔸 := 𝔸) (μ • b) ∪ supp (𝔸 := 𝔸) (μ • h') ∪ Bl with hNl
  have hNs : Nl ⊆ x.seen ∪ Bl ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names := by
    intro a ha
    have hBl' : a ∈ Bl → a ∈ x.seen ∪ Bl ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names :=
      fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
    by_cases haB : a ∈ Bl
    · exact hBl' haB
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      have ha' : a ∈ supp (𝔸 := 𝔸) (μ • b, μ • h') := by
        rw [supp_prod]
        rcases Finset.mem_union.1 ha with ha | ha
        · exact ha
        · exact absurd ha haB
      have h2 := hni (Finset.mem_sdiff.2 ⟨ha', by rw [hBμ]; exact haB⟩)
      rcases Finset.mem_union.1 h2 with h2 | h2
      · exact hvS h2
      · exact hp1S h2
  -- the lazy step of the thread
  have hbsl : BStep M sem x.pool (μ s) Bl Nl .quiet
      (x.pool.setThr (μ s) (μ • κ (μ⁻¹ • μ • b)) (μ • h', (μ • p).2)) :=
    BStep.base hxs hnfμ hpΦ hactl hjw₂ (by rw [← hBμ]; exact hdvμ)
      Finset.subset_union_left
  -- the product of the lazy rest after, and the part shown after
  obtain ⟨u, hu1, hu2⟩ := join_assoc' hjw₂ hΦ
  have hts : Slot.thr (μ s) ∈ x.pool.slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hxs)
  set xp := x.pool.setThr (μ s) (μ • κ (μ⁻¹ • μ • b)) (μ • h', (μ • p).2) with hxp
  set xg : Part 𝔸 W Fml := (u, x.prod.2) with hxg
  have hprodL : BigJoin (xp.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) xp.slots xg := by
    rw [hxp, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts hFr ⟨hu1, hjFr.2⟩
  have hshown : (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl (MvLbl.quiet : MvLbl 𝔸 W Fml Z))) = (u, (SSA.Ve2a996fe.SC.Pool.LzSt.shown x).2) := rfl
  have hMl : Move sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (MvLbl.quiet : MvLbl 𝔸 W Fml Z) σl
      (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl (MvLbl.quiet : MvLbl 𝔸 W Fml Z))) := Move.quiet rfl
  have hFl' : Fits sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl (MvLbl.quiet : MvLbl 𝔸 W Fml Z))) := by
    rw [hshown]
    refine ⟨(w₂', zl.2), ?_, ⟨hFl.agree.hdls, hFl.agree.cells, hFl.agree.runs,
      hFl.agree.stopped⟩, hFl.good, hFl.out⟩
    rw [Cfg.part_env (σ := σl) (g := (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)) (u, (SSA.Ve2a996fe.SC.Pool.LzSt.shown x).2)]
    exact BigJoin.replace Cfg.env_mem_slots hTq ⟨hu2, hjTq.2⟩
  -- the real state after: its names
  have hBN : B ⊆ N := hbs0.made_subset hW
  obtain ⟨hsρ', -⟩ := hbs0.supports hW H.back.pers H.back.noInv hsρ
  set s' : Finset 𝔸 := sN ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given with hs'
  have hgiven : (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  have hso' : Supports (↑s' : Set 𝔸) o :=
    hso.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
  have hsg' : Supports (↑s' : Set 𝔸) g' := by
    refine Cfg.supports_prod hsρ' (fun π hπ => ?_) hprod
    exact (lib_part_smul (M := M) (sem := sem) (F := F) π o).symm.trans (congrArg (SSA.SC.Pool.Env.liberal M sem E F).part (hso' π hπ))
  have hsσ' : Supports (↑s' : Set 𝔸) σr :=
    hsσ.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₁ : Set 𝔸) σr ∧
      Supports (↑s₁ : Set 𝔸)
        ((ρ.setThr s (κ b) (h', p.2), g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1 := by
    refine ⟨s', ?_, hsσ', fun π hπ => ?_, fun a ha => ?_⟩
    · rw [hs', hgiven, Finset.union_empty]
      exact Finset.union_subset
        (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left))
    · show (π • ρ.setThr s (κ b) (h', p.2), π • g', π • o) = (ρ.setThr s (κ b) (h', p.2), g', o)
      rw [hsρ' π hπ, hsg' π hπ, hso' π hπ]
    · rw [hs', hgiven, Finset.union_empty] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · rw [hag a (hsD ha)]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsθ a ha))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_map_of_mem _ ha)))
  -- the clauses after
  have hrestP : BackPool π σl (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl (MvLbl.quiet : MvLbl 𝔸 W Fml Z))
      (θ' • ρ.setThr s (κ b) (h', p.2)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (θ' • ρ.setThr s (κ b) (h', p.2)).pool = (π • xp).pool
      rw [hxp, Cfg.smul_setThr, Cfg.smul_setThr, inv_smul_smul,
        show ((μ • h', (μ • p).2) : Part 𝔸 W Fml) = μ • (h', p.2) from rfl, smul_smul, smul_smul,
        hπμ, show π (μ s) = θ' s by rw [← hπμ]; rfl]
      show (θ' • ρ).pool.insert _ _ = (π • x.pool).pool.insert _ _
      rw [hrest'.pool]
    · rw [Cfg.smul_setThr]
      exact hrest'.tok
    · rw [Cfg.smul_setThr]
      exact hrest'.out
    · exact hrest'.rest
  have hpre : ∀ c ∈ pre, c.2 ∉ Bl ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names := by
    intro c hc h
    have h' : c.2 ∈ Bl := by
      rcases Finset.mem_union.1 h with h | h
      · exact h
      · simp [MvLbl.names] at h
    refine Finset.disjoint_left.1 hB' h' (Finset.mem_union_right _ ?_)
    exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hc))
  have hρ' := hkp hρ
  exact fwdThr_out_skel H hat hag hρ hmvR hacc hFl LRel.quiet hbsl rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hprodL
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hNs hMl hFl'
    (hB'.mono_right Finset.subset_union_left) hnames hat'.round hpre hrestP
    ⟨hat'.tbl.lk, hat'.tbl.th⟩ hat.restTbl hat.restOut hat.dirty hprod hat.tkFree
    hρ' (ho' hρ') hF

end

end SSA.Vf590ad4c.SC.Pool
