module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDetachA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetachA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (BackPool.of_th_dom SelTh backTbl_th)
open _root_.SSA.V96c4f21a.SC.Pool (FwdMoveTo fwdThr_out_skel fwd_priv_apart)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftd_markHeld_join_nocell {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : e.2.2.1 = emp) : Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  rw [he] at j3
  have e3 : b.2.2.1 = a.2.2.1 := join_func j3 (join_emp _)
  refine part_join_iff.2 ⟨j1, j2, ?_, j4⟩
  show Join (a.2.2.1.mapOn H fun c => c.setHeld true) e.2.2.1
    (b.2.2.1.mapOn H fun c => c.setHeld true)
  rw [he, e3]
  exact join_emp _

theorem proof_ftd_supp_hdl_sub (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (hdl W a Q) ⊆ {a} ∪ supp Q :=
  supp_subset fun π hπ => by
    rw [smul_hdl, hπ a (by simp), smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])]

theorem proof_ftd_thrE_part_smul (π : FinPerm 𝔸) (e : ThrE (Part 𝔸 W Fml)) :
    (π • e).part = π • e.part := by
  cases e with
  | running => exact (NomSepAlg.smul_emp (𝔸 := 𝔸) π).symm
  | stopped p => rfl

theorem proof_ftd_sem_emp
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Fml} (hQ : ∀ pq ∈ sem Q, pq = emp) (π : FinPerm 𝔸) :
    ∀ pq ∈ sem (π • Q), pq = emp := by
  intro pq hpq
  have h1 := hsem π⁻¹ _ _ hpq
  rw [inv_smul_smul] at h1
  have h2 := hQ _ h1
  have h3 : π • (π⁻¹ • pq) = π • (emp : Part 𝔸 W Fml) := by rw [h2]
  rw [smul_inv_smul, NomSepAlg.smul_emp (𝔸 := 𝔸)] at h3
  exact h3

end

theorem proof_ftd_prod_thr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q : Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) :
    BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots
        ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) ∧
      Join ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) (hdl W n Q) z := by
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hz ht
  have hzn : z.2.1.val n = some ⟨Q⟩ := hdl_sub (Sub.trans ⟨p', hj⟩ ⟨R, join_comm hpR⟩)
  obtain ⟨y, hy, hyh⟩ := join_xchg hj hpR
  obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hzn)
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  refine ⟨?_, join_hdl_erase hzn⟩
  rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
  exact BigJoin.replace hts hR hy

theorem proof_ftd_prod_detach {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q Q' : Fml} {e : ThrE (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) (hth : σ.th.val n = some (Q', e)) (he : e.part = emp) :
    BigJoin (((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').part g)
        ((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').slots
        ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) ∧
      Join ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) (hdl W n Q) z := by
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hz ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hes : Slot.ent n ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  have hne : Slot.thr t ≠ Slot.ent n := fun h => by cases h
  obtain ⟨e₁, he₁, hje⟩ := hR.take (Finset.mem_erase.2 ⟨hne.symm, hes⟩)
  rw [Cfg.part_ent_of hth, show ((Q', e) : Fml × ThrE (Part 𝔸 W Fml)).2.part = emp from he] at hje
  obtain rfl : R = e₁ := join_func hje (join_comm (join_emp e₁))
  have hzn : z.2.1.val n = some ⟨Q⟩ := hdl_sub (Sub.trans ⟨p', hj⟩ ⟨R, join_comm hpR⟩)
  obtain ⟨y, hy, hyh⟩ := join_xchg hj hpR
  obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hzn)
  refine ⟨?_, join_hdl_erase hzn⟩
  rw [Cfg.part_setThr, Cfg.slots_setThr, Cfg.part_thDel, Cfg.slots_thDel,
    Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨hne, hts⟩)]
  exact BigJoin.del2 emp hts hne he₁ hy

theorem proof_ftd_prod_park {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q Q' : Fml} {e : ThrE (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) (hth : σ.th.val n = some (Q', e)) (he : e.part = emp) :
    ∃ r' : Part 𝔸 W Fml, Join σ.rest (hdl W n Q) r' ∧
      BigJoin ((((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').setRest r').part g)
        (((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').setRest r').slots z := by
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hz ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hes : Slot.ent n ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  have hne : Slot.thr t ≠ Slot.ent n := fun h => by cases h
  obtain ⟨e₁, he₁, hje⟩ := hR.take (Finset.mem_erase.2 ⟨hne.symm, hes⟩)
  rw [Cfg.part_ent_of hth, show ((Q', e) : Fml × ThrE (Part 𝔸 W Fml)).2.part = emp from he] at hje
  obtain rfl : R = e₁ := join_func hje (join_comm (join_emp e₁))
  have hrs : Slot.rest ∈ (σ.slots.erase (Slot.thr t)).erase (Slot.ent n) :=
    Finset.mem_erase.2 ⟨(fun h => by cases h), Finset.mem_erase.2 ⟨(fun h => by cases h),
      Cfg.rest_mem_slots⟩⟩
  obtain ⟨R₂, hR₂, hjr⟩ := he₁.take hrs
  have hfr : σ.part g Slot.rest = σ.rest := rfl
  rw [hfr] at hjr
  obtain ⟨hR', hhR, hpz⟩ := join_assoc hj hpR
  obtain ⟨r', hr', hr'R⟩ := join_xchg hjr (join_comm hhR)
  refine ⟨r', hr', ?_⟩
  have h1 := BigJoin.replace hrs hR₂ hr'R
  have hti : Slot.thr t ∉ (σ.slots.erase (Slot.thr t)).erase (Slot.ent n) := fun h =>
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
  have h2 := BigJoin.put hti h1 hpz
  have hsl : (((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').setRest r').slots =
      insert (Slot.thr t) ((σ.slots.erase (Slot.thr t)).erase (Slot.ent n)) := by
    have hm : Slot.thr t ∈ σ.slots.erase (Slot.ent n) := Finset.mem_erase.2 ⟨hne, hts⟩
    have e1 : insert (Slot.thr t) ((σ.slots.erase (Slot.thr t)).erase (Slot.ent n)) =
        σ.slots.erase (Slot.ent n) := by
      rw [Finset.erase_right_comm, Finset.insert_erase hm]
    rw [Cfg.slots_setRest, Cfg.slots_setThr, Cfg.slots_thDel, Finset.insert_eq_of_mem hm, e1]
  rw [hsl]
  refine h2.congr fun i hi => ?_
  have hin : i ≠ Slot.ent n := fun h => by
    subst h
    rcases Finset.mem_insert.1 hi with h | h
    · exact hne h.symm
    · exact (Finset.ne_of_mem_erase h) rfl
  rw [Cfg.part_setRest, Cfg.part_setThr, Cfg.part_thDel]
  by_cases h1 : i = Slot.thr t
  · subst h1
    simp
  · by_cases h2 : i = Slot.rest
    · subst h2
      simp
    · simp [h1, h2, hin]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftd_shown_hdl {H P : Finset 𝔸} {y z : Part 𝔸 W Fml} {n : 𝔸} {Q : Fml}
    (hj : Join y (hdl W n Q) z) (hn : n ∉ P) :
    Join (markHeld H (stripTok P y)) (hdl W n Q) (markHeld H (stripTok P z)) := by
  have h1 := stripTok_join (P := P) hj
  rw [stripTok_eq_of_disjoint (p := hdl W n Q) (by
    rw [tkn_hdl]; exact Finset.disjoint_singleton_left.2 hn)] at h1
  exact proof_ftd_markHeld_join_nocell h1 rfl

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
  have hnp : μ a ∉ x.priv := fun h => Finset.disjoint_left.1 (fwd_priv_apart hat) h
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
  obtain ⟨hprod, hjx⟩ := proof_ftd_prod_thr (c' := κl PUnit.unit) hprodx C.htx C.hjμ
  set lbl : MvLbl 𝔸 W Fml Z := .node (.detach (μ a)) with hlbl
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := LzSt.ftbOut x xp xg ∅ lbl with hx'
  -- the part shown after, and the formula of the entry
  have hshj : Join (LzSt.shown x') (hdl W (μ a) (μ • Q)) (LzSt.shown x) := proof_ftd_shown_hdl hjx hnp
  have hsz : Sub (LzSt.shown x) zl :=
    sub_of_slot (f := σl.part (LzSt.shown x)) (i := Slot.env) C.hFl.prod Cfg.env_mem_slots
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
  have hsemμ := proof_ftd_sem_emp C.H.back.semEq C.hsemQ μ
  have hpθ : (θ • e).part = emp := by
    rw [proof_ftd_thrE_part_smul, C.hpart, NomSepAlg.smul_emp (𝔸 := 𝔸)]
  have hTL : TAct sem σl.toTbl (LzSt.shown x) (.detach (μ a)) (σl.toTbl.thDel (μ a)) (LzSt.shown x') :=
    TAct.detach (μ a) (μ • Q) (θ • e) hshj hsemμ hσl' hpθ
  have hMl : Move sem σl (LzSt.shown x) lbl (σl.withTbl (σl.toTbl.thDel (μ a))) (LzSt.shown x') :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thDel (μ a))) (LzSt.shown x') :=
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
    C.ho hat.dirty hat.dirtyTh C.hbj (hat.tkFree.mono_left (tkn_subset_of_join hjx)) C.hpool'
    C.hout' C.hF

end

end SSA.V13afee2b.SC.Pool
