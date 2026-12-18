module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrDetachA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetachA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (ftd_prod_thr ftd_sem_emp ftd_shown_hdl ftd_thrE_part_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftd_out {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Jr : Zr → Part 𝔸 W Fml → Prop} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {z : Part 𝔸 W Fml}
    {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml} {s a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p' : Part 𝔸 W Fml} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} {μ : FinPerm 𝔸}
    (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl σl zl s a κ p
      p' Q e μ)
    (hA : μ a ∉ (bdPerm pre • x.pool).th.dom) (hpk : μ a ∉ x.park.2.1.dom)
    (hσl : σl.th.val (μ a) = some (θ • (Q, e))) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) := by
  have hat := C.hat
  have hI := C.hI
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hnp : μ a ∉ x.priv := fun h => Finset.disjoint_left.1 (fwd_priv_apart hat.toFwdAtW) h
    (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hσl))
  have hxth : μ a ∉ x.pool.th.dom := fun h => by
    apply hA
    obtain ⟨e₁, he₁⟩ := FMap.mem_dom_iff.1 h
    have h1 : (bd • x.pool.th).val (bd (μ a)) = some (bd • e₁) := FMap.smul_val_of_some bd he₁
    rw [C.hbda] at h1
    exact FMap.mem_dom_of_eq_some h1
  have hseen : μ a ∈ x.seen := tkn_subset_of_supports hI.seenProd C.hmem
  -- the lazy thread, and the product after
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set κl : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, μ a⟩ → Tree (thrSigF 𝔸 Fml S).R Y :=
    fun r => μ • κ (μ⁻¹ • r) with hκl
  set xp : Cfg 𝔸 S W Fml Y := x.pool.setThr (μ s) (κl PUnit.unit) (μ • p') with hxp
  set xg : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1.erase (μ a), x.prod.2.2) with hxg
  obtain ⟨hprod, hjx⟩ := ftd_prod_thr (c' := κl PUnit.unit) hprodx C.htx C.hjμ
  set lbl : MvLbl 𝔸 W Fml Z := .node (.detach (μ a)) with hlbl
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg ∅ lbl with hx'
  -- the part shown after, and the formula of the entry
  have hshj : Join (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') (hdl W (μ a) (μ • Q)) (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := ftd_shown_hdl hjx hnp
  have hsz : Sub (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl :=
    sub_of_slot (f := σl.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)) (i := Slot.env) C.hFl.prod Cfg.env_mem_slots
  have hsub : Sub (hdl W (μ a) (μ • Q)) zl := Sub.trans ⟨_, hshj⟩ hsz
  have hQθ : μ • Q = θ • Q := by
    have h1 := hdl_sub hsub
    have h2 := C.hFl.agree.hdls (μ a)
    rw [h1, show σl.toTbl.th.val (μ a) = σl.th.val (μ a) from rfl, hσl] at h2
    have h3 : (some ⟨μ • Q⟩ : Option (Excl Fml)) = some ⟨θ • Q⟩ := h2
    injection h3 with h4
    injection h4
  have hσl' : σl.toTbl.th.val (μ a) = some (μ • Q, θ • e) := by
    show σl.th.val (μ a) = _
    rw [hσl, hQθ]
    rfl
  have hsemμ := ftd_sem_emp C.H.back.semEq C.hsemQ μ
  have hpθ : (θ • e).part = emp := by
    rw [ftd_thrE_part_smul, C.hpart, NomSepAlg.smul_emp (𝔸 := 𝔸)]
  have hTL : TAct sem σl.toTbl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (.detach (μ a)) (σl.toTbl.thDel (μ a)) (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') :=
    TAct.detach (μ a) (μ • Q) (θ • e) hshj hsemμ hσl' hpθ
  have hMl : Move sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) lbl (σl.withTbl (σl.toTbl.thDel (μ a))) (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thDel (μ a))) (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') :=
    TAct.fitsAt_env hTL trivial C.hFl
  -- the step of the lazy thread
  have hbsl : BStep M sem x.pool (μ s) ∅ ∅ (.node (.detach (μ a))) xp :=
    BStep.node C.htx NodeOf.detach
      (TAct.detach (T := x.pool.toTbl.thIns (μ a) (μ • Q, .running)) (μ a) (μ • Q) .running C.hjμ
        hsemμ (FMap.val_insert_self _ _ _) rfl)
  -- the real move
  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) :=
    EMove.mk C.hfit (Or.inl ⟨RsThr.thr (LRel.node _) C.hb, C.hacc⟩) C.hMv C.hF
      (Finset.disjoint_empty_left _)
  -- the clauses after
  have hrest0 : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (θ • ρ.setThr s (κ PUnit.unit) p').pool = (bd • xp).pool
      rw [hxp, Cfg.smul_setThr, Cfg.smul_setThr, smul_smul, C.hbdμ, smul_smul, C.hbdμ,
        ← FinPerm.mul_apply, C.hbdμ]
      show (θ • ρ).pool.insert _ _ = (bd • x.pool).pool.insert _ _
      rw [hat.rest.pool]
      rfl
    · rw [Cfg.smul_setThr]
      exact hat.rest.tok
    · rw [Cfg.smul_setThr]
      exact hat.rest.out
    · exact hat.rest.rest
  have hrest : BackPool bd (σl.withTbl (σl.toTbl.thDel (μ a))) x'
      (θ • ρ.setThr s (κ PUnit.unit) p') :=
    BackPool.of_th_dom hrest0 fun b hb => by
      have hb' : b ≠ μ a := fun h => hxth (h ▸ hb)
      show b ∈ (σl.th.erase (μ a)).dom ↔ b ∈ σl.th.dom
      rw [FMap.dom_erase, Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨hb', h⟩⟩
  have hsel : SelTh bd ∅ x (μ a) := ⟨hA, by simp [hpk]⟩
  have htbl0 := backTbl_th hat.tbl (μ a) hsel
    (σ' := σl.withTbl (σl.toTbl.thDel (μ a)))
    (τ' := (θ • ρ.setThr s (κ PUnit.unit) p').withTbl
      (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) rfl rfl
    (fun b hb => FMap.val_erase_of_ne _ hb)
    (fun b hb => by
      show (θ • σr.th.erase a).val b = (θ • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
      intro h
      apply hb
      rw [← C.hθa, ← h, FinPerm.apply_inv_self])
    (by
      show (θ • σr.th.erase a).val (μ a) = (σl.th.erase (μ a)).val (μ a)
      rw [← C.hθa, FMap.smul_val_apply, FMap.val_erase_self, C.hθa, FMap.val_erase_self]
      rfl)
  have htbl : BackTbl bd ∅ (σl.withTbl (σl.toTbl.thDel (μ a))) x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) := ⟨htbl0.lk, htbl0.th⟩
  have hpre : ∀ b ∈ pre, b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    have h' : b.2 = μ a := by simpa [hlbl, MvLbl.names, Lbl.names] using h
    exact hat.proph.seen b hb (h' ▸ hseen)
  exact fwdThr_out_skel C.H hat (fun _ _ => rfl) C.hpool hmvR C.hacc C.hFl (LRel.node _) hbsl rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hprod
    (Finset.disjoint_singleton_left.2 fun h => Finset.disjoint_left.1 hat.tkFree C.hmem h)
    (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI.tkWait C.hmem))
    (Finset.empty_subset _) hMl hFl' (Finset.disjoint_empty_left _) C.hnames
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩ hpre hrest htbl hat.restTbl
    C.ho hat.dirty C.hbj (hat.tkFree.mono_left (tkn_subset_of_join hjx)) C.hpool'
    C.hout' C.hF

end

end SSA.Vf590ad4c.SC.Pool
