module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPreStart.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [NomSepAlg 𝔸 W] in
private theorem ps_tkn_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 := by
  intro a ha
  rw [show p.2 = (p.2.1, p.2.2) from rfl, supp_prod, show p.2.2 = (p.2.2.1, p.2.2.2) from rfl,
    supp_prod]
  simp only [tkn, Finset.mem_union] at ha
  rcases ha with (h | h) | h
  · exact Finset.mem_union_left _ (FMap.dom_subset_supp _ h)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (FMap.dom_subset_supp _ h))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (FMap.dom_subset_supp _ h))

private theorem ps_tkn_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    tkn c ⊆ (tkn a ∪ tkn b : Finset 𝔸) := by
  obtain ⟨-, h1, h2, h3⟩ := part_join_iff.1 h
  intro x hx
  simp only [tkn, Finset.mem_union, FMap.join_dom h1, FMap.join_dom h2, FMap.join_dom h3] at hx ⊢
  tauto

private theorem ps_supp_snd (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.2 ⊆ supp (𝔸 := 𝔸) p :=
  supports_iff_supp.1 fun π hπ => congrArg Prod.snd (supp_supports (𝔸 := 𝔸) p π hπ)

theorem PreStart.proof_backStart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {g z₀ : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hF : FitsAt sem σ g z₀)
    (hm : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B N
      (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (LzSt.shown x₁))
    (hfit : Fits sem σ' (LzSt.shown x₁))
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1))
    (hK : Known (Env.lazyOf M sem E G Rs F) (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' (Sum.inl x₁)) :
    BackStart M sem E own G Rs F (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' x₁ := by
  obtain ⟨hNB, u, -, hpool, henv, hwait, hpriv, hbd, hpark, hseen, hprod, hsupp⟩ :=
    LzThr.cont_start hm
  subst N
  generalize hsh : (LzSt.shown x₁) = g' at hmv
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z) = l at hmv
  cases hmv with
  | quiet => cases hl
  | node => cases hl
  | cont ho hp hj =>
  cases hl
  -- the names of the state before
  have hDσ : Supports (↑D : Set 𝔸) σ := hP.known.pool
  have hDst : Supports (↑D : Set 𝔸) (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hP.known.state
  have hDg : supp (𝔸 := 𝔸) g ⊆ D := supports_iff_supp.1 (LzSt.supports_iff.1 hDst).2.1
  have hDo : Supports (↑D : Set 𝔸) o := (LzSt.supports_iff.1 hDst).2.2.1
  obtain ⟨hDop, -, hDoe, -, -⟩ := LibSt.supports_iff.1 hDo
  have key : ∀ T : Finset 𝔸, Supports (↑T : Set 𝔸) σ → s ∈ T ∧ Supports (↑T : Set 𝔸) r ∧
      Supports (↑T : Set 𝔸) (σ.tokPart s) ∧ Supports (↑T : Set 𝔸) ((σ.dropOut s).dropTok s) := by
    intro T hT
    have hout : Supports (↑T : Set 𝔸) σ.out := fun π hπ => congrArg Cfg.out (hT π hπ)
    have hsT : s ∈ T := FMap.dom_subset_of_supports hout (FMap.mem_dom_of_eq_some ho)
    refine ⟨hsT, fun π hπ => congrArg Prod.snd (FMap.supports_val hout ho π hπ),
      fun π hπ => ?_, fun π hπ => ?_⟩
    · unfold Cfg.tokPart
      rw [smul_optTok, Cfg.smul_tok_val, hT π hπ, hπ s hsT]
    · rw [Cfg.smul_dropTok, Cfg.smul_dropOut, hT π hπ, hπ s hsT]
  obtain ⟨hsD, hDr, hDt, hDσ'⟩ := key D hDσ
  obtain ⟨s₀, hs₀σ, hs₀f⟩ := hP.conf
  obtain ⟨-, hs₀r, hs₀t, hs₀σ'⟩ := key s₀ hs₀σ
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hDp' := (supp_join_subset hp).trans (Finset.union_subset (supports_iff_supp.1 hDr)
      (supports_iff_supp.1 hDt))
  have hDg' : supp (𝔸 := 𝔸) g' ⊆ D :=
    (supp_join_subset hj).trans (Finset.union_subset hDg hDp')
  -- the table of the rest is empty
  have htbl : x₁.pool.toTbl = Tbl.nil := by rw [hpool]; rfl
  have hsh' : (LzSt.shown x₁) = x₁.prod := by
    unfold LzSt.shown
    rw [hpriv, show x₁.pool.lk = FMap.empty from congrArg Tbl.lk htbl, FMap.dom_empty,
      Finset.empty_sdiff, Finset.filter_empty, markHeld_empty, stripTok_empty]
  have hprodg : x₁.prod = g' := hsh'.symm.trans hsh
  -- the whole after the move is the whole before it
  have hbig : BigJoin (((σ.dropOut s).dropTok s).part g') ((σ.dropOut s).dropTok s).slots z₀ :=
    Cfg.bigJoin_cont hF.prod ho hp hj
  -- the names seen support the pool of the rest
  have hsnst : Supports (↑sn : Set 𝔸) (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) := by
    refine LzSt.supports_iff.2 ⟨fun π _ => ?_, hP.seen.2.2.2, hP.seen.2.2.1,
      Finset.empty_subset _, Finset.empty_subset _, fun b hb => by simp [LzSt.start] at hb,
      subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
    show π • (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) = _
    rw [Cfg.smul_mk, Tbl.smul_nil, FMap.smul_empty, FMap.smul_empty, FMap.smul_empty,
      NomSepAlg.smul_emp]
    rfl
  have hu := hsupp sn hP.seen.2.1 hsnst
  have hnm : (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml Z).names =
      {s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) := rfl
  have hgv : (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml Z).given =
      {s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) := rfl
  have hseenPool : Supports (↑x₁.seen : Set 𝔸) x₁.pool := by
    rw [hpool, hseen]
    intro π hπ
    have hfix : ∀ a ∈ (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml Z).names, π a = a :=
      fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))
    rw [hnm] at hfix
    have hπs : π s = s := hfix s (by simp)
    have hπr : π • r = r := (supp_supports (𝔸 := 𝔸) r) π
      fun a ha => hfix a (by simp [Finset.mem_coe.1 ha])
    have hπk : π • σ.tok.val s = σ.tok.val s :=
      (supp_supports (𝔸 := 𝔸) (σ.tok.val s)) π
        fun a ha => hfix a (by simp [Finset.mem_coe.1 ha])
    have hπu : π • u = u := hu π fun a ha => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with h | h
      · exact hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ h))
      · rw [hgv] at h
        exact hfix a h
    rw [Cfg.smul_putTok, Cfg.smul_setThr, Cfg.smul_mk, Tbl.smul_nil, FMap.smul_empty,
      FMap.smul_empty, FMap.smul_empty, NomSepAlg.smul_emp, hπs, hπr, hπk, hπu]
  -- the own of the part shown
  obtain ⟨R₀, -, hR₀⟩ := hbig.take Cfg.env_mem_slots
  have hR₀' : Join g' R₀ z₀ := hR₀
  refine
    { tbl := htbl
      rout := by rw [hpool]; rfl
      priv := hpriv
      bound := hbd
      park := hpark
      known := hK
      fit := hfit
      prodOk := by rw [henv]; exact hprod
      libProd := by rw [henv]; exact hP.libProd
      libFix := ⟨sn, hP.seen.2.1, by rw [henv]; exact hP.seen.2.2.1,
        by rw [hseen]; exact Finset.subset_union_left.trans Finset.subset_union_left,
        by rw [hwait]; exact (hBD.mono_right hP.seen.1).symm⟩
      seenPool := hseenPool
      seenWait := by
        rw [hwait, hseen]; exact Finset.subset_union_right.trans Finset.subset_union_left
      conf := ⟨D ∩ s₀, hDσ'.inter hs₀σ', by
        rw [hwait, henv]
        exact Finset.disjoint_union_right.2
          ⟨(hBD.mono_right Finset.inter_subset_left).symm,
            hs₀f.mono_left Finset.inter_subset_right⟩⟩
      libConf := by
        obtain ⟨s₁, h1, h2, h3⟩ := hP.libConf
        refine ⟨D ∩ s₁, ?_, ?_, ?_⟩
        · rw [henv]; exact hDop.inter h1
        · rw [henv]; exact hDoe.inter h2
        · rw [hwait, henv]
          exact Finset.disjoint_union_right.2
            ⟨(hBD.mono_right Finset.inter_subset_left).symm,
              h3.mono_left Finset.inter_subset_right⟩
      noOwn := by
        rw [hprodg, hwait]
        have h1 : own g'.1 ⊆ own z₀.1 := H.ownSub _ _ _ (part_join_iff.1 hR₀').1
        exact (hd.mono_right Finset.subset_union_right).symm.mono_left
          (h1.trans (H.ownSupp _))
      shWait := by
        rw [hsh, hwait]
        exact (hBD.mono_right ((ps_supp_snd g').trans hDg')).symm
      restThr := by
        rw [hpool, hwait]
        rw [Finset.disjoint_left]
        intro a ha
        have has : a = s := by
          simpa [Cfg.putTok, Cfg.setThr] using ha
        subst has
        intro h
        rcases Finset.mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 hP.outThr (FMap.mem_dom_of_eq_some ho) h
        · exact Finset.disjoint_left.1 hBD h hsD
      libThr := by rw [henv]; exact hP.libThr
      libTok := by
        rw [henv]
        exact hP.libTok.mono_left (by
          show (σ.tok.erase s).dom ⊆ σ.tok.dom
          rw [FMap.dom_erase]; exact Finset.erase_subset _ _)
      libPrivThr := by rw [henv]; exact hP.libPrivThr
      libOld := by rw [henv]; exact hP.libOld
      tkFree := by
        rw [hprodg, henv]
        refine Finset.disjoint_left.2 fun a ha hf => ?_
        rcases Finset.mem_union.1 (ps_tkn_join hj ha) with h | h
        · exact Finset.disjoint_left.1 hP.tkFree h hf
        · rcases Finset.mem_union.1 (ps_tkn_join hp h) with h | h
          · exact Finset.disjoint_left.1 hs₀f
              (supports_iff_supp.1 hs₀r (ps_supp_snd r (ps_tkn_supp r h))) hf
          · exact Finset.disjoint_left.1 hs₀f
              (supports_iff_supp.1 hs₀t (ps_supp_snd _ (ps_tkn_supp _ h))) hf
      gFree := by rw [henv]; exact hP.gFree
      oldTok := fun z' hz' => by
        rw [hsh] at hz'
        rw [BigJoin.func hz'.prod hbig, henv]
        exact hP.oldTok z₀ hF }

end

end SSA.Ve2a996fe.SC.Pool
