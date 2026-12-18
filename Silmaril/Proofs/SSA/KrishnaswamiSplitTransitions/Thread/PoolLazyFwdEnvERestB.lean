module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdEnvERestB.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvQ.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERestB.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V086d6bf5.SC.Pool (fwd_move_keys fwd_move_slotFree fwdk_keys_of)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_prod fee_bsEnv_tight fee_lazy_move_start fee_move_round fee_tkn_strip)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fee_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb l₀)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N l₀ acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  -- the real move, as a move of the system: the names of the real side after it are known
  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨l₀, hl, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hbs hfree hpriv hMv hF hstart hfit hK'
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  -- the move of the liberal environment beside the rest: the take of a result of the rest is
  -- excluded
  have hro := hat.restOut
  simp only at hro
  have hg0 := hat.prodR
  simp only at hg0
  cases hm with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    rw [hro, FMap.val_empty] at hout
    exact absurd hout (by simp)
  | env hlibmv _ hok hprod =>
  -- the phase: before the result of the round is taken
  rcases hat.phase with ⟨-, gx, sn, hx, hgx, hP⟩ | ⟨hne, -⟩
  swap
  · exact absurd hstart hne
  have hρ : ρ = cfg0 S Y := hat.rest_cfg0 hx
  subst hρ
  -- the prophecy is empty at a start state
  have hpre : pre = [] := by
    rcases pre with _ | ⟨b, pre⟩
    · rfl
    · have h := hat.proph.wait b List.mem_cons_self
      rw [hx] at h
      simp [LzSt.start, FMap.empty] at h
  subst hpre
  generalize he : x.env = e at hx hgx hP hgv
  subst hx
  subst hgx
  clear he
  have libN : (SSA.SC.Pool.Env.liberal M sem E F).Named G :=
    SSA.SC.Pool.Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  -- the real part before and after
  have hg : g = (SSA.SC.Pool.Env.liberal M sem E F).part o := bigJoin_cfg0_eq (X := Y) hg0
  have hg' : g' = (SSA.SC.Pool.Env.liberal M sem E F).part o' := bigJoin_cfg0_eq (X := Y) hprod
  -- the names of the real state
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGDl : G ⊆ Dl := hP.seen.2.1.trans hP.seen.1
  have hGD : G ⊆ D := hat.gKnown
  obtain ⟨zl, hzl⟩ := hat.fitL
  rw [shown_start_eq] at hzl
  have hsl0 : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part ((SSA.SC.Pool.Env.liberal M sem E F).part e) i)) e.free :=
    fun i hi => by have := hat.slotFree i hi; rw [shown_start_eq] at this; exact this
  -- the names that the pool gives are names of the real state
  have hgs : lb.given ⊆ s := hMv.given_subset hsσ
  obtain ⟨hgeq, hneq⟩ := hl.names_noRes
  -- the renaming after
  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ e.free with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'N⟩ := Sys.exists_perm_into θ A N hFi
  have hNA : ∀ a ∈ N, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hNV : Disjoint (N.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'N a ha (hNA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => Finset.mem_filter.2 ⟨hsD ha, hsθ a ha⟩
  have hGA : ∀ a ∈ G, a ∈ A := fun a ha =>
    Finset.mem_filter.2 ⟨hGD ha, by rw [hat.fixG a ha]; exact hGDl ha⟩
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha => (hθ'A a (hGA a ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hθ'A a (hsA a ha)
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'o : θ' • o = e := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  subst hθ'o
  -- what the pool gives, renamed, is what it gives renamed by `θ`
  have hgv' : Disjoint (θ' • l₀).given (θ' • o).free := by
    rw [MvLbl.given_smul, ← hgeq]
    have hmap : lb.given.map θ'.toEmbedding = (θ • lb).given := by
      rw [MvLbl.given_smul]
      rw [Finset.map_eq_image, Finset.map_eq_image]
      exact Finset.image_congr fun a ha => by
        simp only [FinPerm.toEmbedding_apply]; exact hθ'A a (hsA a (hgs ha))
    rw [hmap]
    exact hgv
  set N' : Finset 𝔸 := N.map θ'.toEmbedding with hB'
  -- the move of `E`, renamed
  have hbs' : BsEnv sem E ((θ' • o).pool, (θ' • o).prod, (θ' • o).env) N' N' (θ' • l₀) acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) :=
    hbs.smul hsem hNE hθ'G
  have hpart : ∀ q : (SSA.SC.Pool.Env.liberal M sem E F).Q, (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • q) = θ' • (SSA.SC.Pool.Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G
  have hok' : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o)) (θ' • l₀) ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    rw [hpart, hpart]; exact hok.smul hsem θ'
  have htbl : (θ • σr).toTbl = σ.toTbl := hat.tbl_start
  -- the move of the lazy pool
  have hMv' := Move.smul hsem θ' hMv
  rw [hθ'σ, hg, hg', ← hpart, ← hpart] at hMv'
  obtain ⟨lz, σ', hlz, hMvl, hR', htbl'⟩ :=
    fee_move_round hat.round htbl (LRel.smul_noRes θ' hl) hMv'
  have hfitσ : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    obtain ⟨w, hw⟩ := hF.smul hsem θ'
    rw [hg', ← hpart] at hw
    exact ⟨w, fitsAt_round hR' htbl' hw⟩
  have hfr : (θ' • o').free = (θ' • o).free := by
    show o'.free.map θ'.toEmbedding = o.free.map θ'.toEmbedding
    rw [hfree]
  have hpv : (θ' • o').priv = (θ' • o).priv := by
    show o'.priv.map θ'.toEmbedding = o.priv.map θ'.toEmbedding
    rw [hpriv]
  have hd : Disjoint N' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.subset_union_left)
  -- the lazy move
  have hmove := fee_lazy_move_start (M := M) (F := F) (G := G) (Rs := Rs) (sn := sn)
    hlz hbs' hfr hpv hok' hzl hMvl hfitσ hd
  have hmove0 := fee_lazy_move_start (M := M) (F := F) (G := G) (Rs := Rs) (sn := sn)
    (e := (LibSt.noFree (θ' • o))) (e' := (LibSt.noFree (θ' • o'))) hlz hbs' rfl hpv hok' hzl hMvl hfitσ hd
  have hP' := PreStart.move hW H.back.noInv H.back.pers hNE hP hmove0 rfl
  -- the names of the real state after
  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((cfg0 S Y, g, o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, hl₀S⟩ := BsEnv.made libN Finset.subset_union_right hqs
    (BsEnv.env (σ₂ := cfg0 S Y) (g₁ := g) hlibmv (fun l' _ => by simp [FMap.empty]) hok hprod)
  have hsub : s ∪ G ∪ N ∪ l₀.given ⊆ s ∪ G ∪ N := by
    rw [← hgeq]
    exact Finset.union_subset subset_rfl
      (hgs.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸) ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 hsub)
  have hlbS : lb.names ⊆ s ∪ G ∪ N := by
    rw [hneq]; exact (MvLbl.supports_iff.1 hl₀S).trans hsub
  have hσ'S : Supports (↑(s ∪ G ∪ N) : Set 𝔸) σr' :=
    hMv.supports (hsσ.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))) hlbS
  have hs'D : s ∪ G ∪ N ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr ha)
  have hnames : ∃ s₀ : Finset 𝔸, s₀ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₀ : Set 𝔸) σr' ∧
      Supports (↑s₀ : Set 𝔸) ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₀, θ' a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1 := by
    refine ⟨s ∪ G ∪ N, hs'D, hσ'S, hstS, ?_⟩
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (by rw [hθ'A a (hsA a ha)]; exact hsθ a ha))
    · exact Or.inl (Or.inl (by rw [hθ'G a ha]; exact hGDl ha))
    · exact Or.inl (Or.inr (Finset.mem_map_of_mem _ ha))
  -- the stand-ins of the liberal environment after: the old threads, `E` and the tokens of the
  -- part shown have none
  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  simp only [LzSt.start] at hs₁p hs₁e hs₁f
  have hGs₁ : G ⊆ s₁ ∪ G := Finset.subset_union_right
  have hpr : Supports (↑(s₁ ∪ G) : Set 𝔸) (θ' • o).prod :=
    Cfg.supports_prod (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (supports_iff_supp.2 (hNE.supp_part hGs₁
        (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hP.libProd
  obtain ⟨h1, -⟩ := hbs'.made hNE hGs₁ (supports_pair
    (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (supports_pair hpr (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left))))
  have hX : Disjoint (s₁ ∪ G ∪ N' ∪ (θ' • l₀).given) (θ' • o').free := by
    rw [hfr]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hs₁f, hat.gFree⟩, ?_⟩, hgv'⟩
    exact hNV.mono_right Finset.subset_union_right
  have hlib : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) (θ' • o').pool ∧
      Supports (↑s₀ : Set 𝔸) (θ' • o').env ∧ Disjoint s₀ (θ' • o').free :=
    ⟨s₁ ∪ G ∪ N' ∪ (θ' • l₀).given, fun π hπ => congrArg Prod.fst (h1 π hπ),
      fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ), hX⟩
  have hprod' : BigJoin ((θ' • o').pool.part (E.part (θ' • o').env)) (θ' • o').pool.slots
      (θ' • o').prod := by
    exact fee_bsEnv_prod hbs'
  have htk : Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o'))) (θ' • o').free := by
    have hpr' : Supports (↑(s₁ ∪ G ∪ N' ∪ (θ' • l₀).given) : Set 𝔸) (θ' • o').prod :=
      Cfg.supports_prod (fun π hπ => congrArg Prod.fst (h1 π hπ))
        (supports_iff_supp.2 (hNE.supp_part
          (Finset.subset_union_right.trans (Finset.subset_union_left.trans
            Finset.subset_union_left))
          (fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ)))) hprod'
    exact hX.mono_left ((fee_tkn_strip _ _).1.trans
      ((tkn_subset_supp _).trans (supports_iff_supp.1 hpr')))
  have hθg : θ' • g' = (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o') := by rw [hg', hpart]
  -- the keys and the tokens of the lazy pool after: the name that the label makes is made by `E`
  have hmadeD : Disjoint lz.made (θ' • o).free := by
    rw [LRel.made_noRes hlz]
    exact (hNV.mono_right Finset.subset_union_right).mono_left (hbs'.fresh hNE)
  have hkf : Disjoint (σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom) (θ' • o').free := by
    rw [hfr]
    exact Disjoint.mono_left (fwd_move_keys hMvl)
      (Finset.disjoint_union_left.2 ⟨fwdk_keys_of hat.keyFree, hmadeD⟩)
  have hsf : ∀ i ∈ σ'.slots,
      Disjoint (tkn (σ'.part ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) i)) (θ' • o').free := by
    rw [hfr]
    exact fwd_move_slotFree hMvl hzl hfitσ (fwdk_keys_of hat.keyFree)
      hsl0 hmadeD
  refine ⟨θ', [], gh, LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) (θ' • o') (sn ∪ N' ∪ lz.names), _, _,
    hmove, Relation.ReflTransGen.refl, fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_⟩
  exact fwdAt_start_at gh hθ'G hnames (hGD.trans (Finset.subset_union_left.trans
    Finset.subset_union_left)) rfl hR' htbl' rfl hP' hθg hlib htk (by rw [hfr]; exact hat.gFree)
    hkf hsf (by
      rw [hfr]; have h := hat.freeSeen
      exact h.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Known.move hat.knownL hmove) hK' hfitσ hF

end

end SSA.Vf590ad4c.SC.Pool
