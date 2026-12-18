module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrDetachB.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrDetachA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetachB.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (ftd_prod_detach ftd_sem_emp ftd_thrE_part_smul)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at ftf_shown_eq)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Jr : Zr → Part 𝔸 W Fml → Prop} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {z : Part 𝔸 W Fml}
    {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml} {s a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p' : Part 𝔸 W Fml} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} {μ : FinPerm 𝔸}

theorem proof_ftd_na (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl σl zl
      s a κ p p' Q e μ) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p₁ : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p₁) := fun k v κ' p₁ h => by
  rw [C.htx] at h
  have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
  cases this

theorem proof_ftd_pool_after (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) {T : Tbl 𝔸 W Fml} :
    (θ • ρ.setThr s (κ PUnit.unit) p').pool =
      (bdPerm pre • (x.pool.withTbl T).setThr (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit)
        (μ • p')).pool := by
  rw [Cfg.smul_setThr, Cfg.smul_setThr, smul_smul, C.hbdμ, smul_smul, C.hbdμ,
    ← FinPerm.mul_apply, C.hbdμ]
  show (θ • ρ).pool.insert _ _ = (bdPerm pre • x.pool).pool.insert _ _
  rw [C.hat.rest.pool]
  rfl

theorem proof_ftd_real_th_ne (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) (n : 𝔸) (hn : n ≠ μ a) :
    (θ • (σr.toTbl.thDel a)).th.val n = (θ • σr.toTbl).th.val n := by
  show (θ • σr.th.erase a).val n = (θ • σr.th).val n
  rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
  intro h
  apply hn
  rw [← C.hθa, ← h, FinPerm.apply_inv_self]

theorem proof_ftd_real_th_self (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc
      Dl σl zl s a κ p p' Q e μ) :
    (θ • (σr.toTbl.thDel a)).th.val (μ a) = none := by
  rw [← C.hθa]
  exact thDel_smul_self θ σr.toTbl a

theorem proof_ftd_own_gone (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) {T : Tbl 𝔸 W Fml} (hT : T.th = x.pool.th.erase (μ a)) :
    μ a ∉ (bdPerm pre • T).th.dom := by
  intro h
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 h
  have h1 : (bdPerm pre • T.th).val (μ a) = some v := hv
  rw [FMap.smul_val, FinPerm.inv_apply_of_fixes C.hbda, hT, FMap.val_erase_self] at h1
  cases h1

theorem proof_ftd_own_priv (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ)
    (hxth : x.pool.th.val (μ a) = some (μ • (Q, e))) (hP : μ a ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) := by
  have hat := C.hat
  have hI := C.hI
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hsemμ := ftd_sem_emp C.H.back.semEq C.hsemQ μ
  have hpμ : (μ • e).part = emp := by
    rw [ftd_thrE_part_smul, C.hpart, NomSepAlg.smul_emp (𝔸 := 𝔸)]
  have hxth' : x.pool.toTbl.th.val (μ a) = some (μ • Q, μ • e) := hxth
  have hTl : TAct sem x.pool.toTbl (μ • p) (.detach (μ a)) (x.pool.toTbl.thDel (μ a)) (μ • p') :=
    TAct.detach (μ a) (μ • Q) (μ • e) C.hjμ hsemμ hxth' hpμ
  set κl : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, μ a⟩ → Tree (thrSigF 𝔸 Fml S).R Y :=
    fun r => μ • κ (μ⁻¹ • r) with hκl
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s) ∅ ∅
      (((x.pool.withTbl x.pool.toTbl).withTbl (x.pool.toTbl.thDel (μ a))).setThr (μ s)
        (κl PUnit.unit) (μ • p')) :=
    Step.detach C.htx hTl
  set σ₂' : Cfg 𝔸 S W Fml Y :=
    ((x.pool.withTbl x.pool.toTbl).withTbl (x.pool.toTbl.thDel (μ a))).setThr (μ s)
      (κl PUnit.unit) (μ • p') with hσ₂'
  obtain ⟨hprod, hjx⟩ := ftd_prod_detach (σ := x.pool.withTbl x.pool.toTbl) (c' := κl PUnit.unit)
    hprodx C.htx C.hjμ hxth' hpμ
  set g₁' : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1.erase (μ a), x.prod.2.2) with hg₁'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
  have hx'e : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
      x.park⟩ := by
    rw [Finset.union_empty, Finset.union_empty]
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) :=
    ftf_shown_eq (B := ∅) rfl (Finset.union_empty _).symm (Finset.disjoint_empty_left _)
      (stripTok_eq_of_join hjx rfl (by rw [tkn_hdl]; exact Finset.singleton_subset_iff.2 hP))
  have hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) x.pool.toTbl ∧ supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s₀ :=
    fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact C.H.fEq θ hat.fixG o.env (C.hacc h)
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ ∅ (.node (.detach a)) acc
      (ρ.setThr s (κ PUnit.unit) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) C.hb, C.hacc⟩
  obtain ⟨s₀, hs'D, hs'σ, hs'q, hs'θ⟩ := C.hnames
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.thDel a)) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  have hfe : (x.pool.th.erase (μ a)).dom.filter (fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) =
      x.pool.th.dom.filter (fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) := by
    ext b
    simp only [FMap.dom_erase, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun h => h2 (h ▸ hP), h1⟩, h2, h3⟩
  have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨proof_ftd_pool_after C, ?_, ?_, ?_⟩
    · rw [Cfg.smul_setThr]
      exact hat.rest.tok
    · rw [Cfg.smul_setThr]
      exact hat.rest.out
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun b => (((x.pool.th.erase (μ a)).val b).map fun e => e.2.part).getD emp)
        ((x.pool.th.erase (μ a)).dom.filter fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) ph
      rw [hfe]
      refine hph.congr fun b hb => ?_
      have hne : b ≠ μ a := fun h => (Finset.mem_filter.1 hb).2.1 (h ▸ hP)
      rw [FMap.val_erase_of_ne _ hne]
  have hσla : σl.th.val (μ a) = none := FMap.val_eq_none fun h =>
    Finset.disjoint_left.1 (fwd_priv_apart hat.toFwdAtW) hP (Finset.mem_union_right _ h)
  have htbl : BackTbl bd ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) := by
    refine ftf_backTbl_update_at (ℓ := μ a) hat.tbl C.hbda (fun n _ => rfl)
      (fun n hn => FMap.val_erase_of_ne _ hn) (fun n _ => Iff.rfl) (fun n _ => Iff.rfl)
      (fun n _ => Iff.rfl) (fun n _ => rfl) (fun n hn => proof_ftd_real_th_ne C n hn)
      (hat.tbl.lk (μ a)) ?_
    have hg : μ a ∉ (bd • x'.pool).th.dom := proof_ftd_own_gone C (T := x'.pool.toTbl) rfl
    show (θ • (σr.toTbl.thDel a)).th.val (μ a) = _
    rw [proof_ftd_real_th_self C, ite_eq_right hg, hσla]
    exact (ite_self _).symm
  have hthPriv : x'.pool.th.dom ⊆ x'.priv := fun b hb => by
    have h1 : b ∈ (x.pool.th.erase (μ a)).dom := hb
    rw [FMap.dom_erase] at h1
    exact hat.thPriv (Finset.mem_of_mem_erase h1)
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl) (k₀ := emp)
    (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s) (B' := ∅) (N' := ∅) C.H hat C.hfit hrm
    C.hMv C.hF (Finset.disjoint_empty_left _) C.hFl OwnKind.plain hstl (proof_ftd_na C) (join_emp _)
    (join_emp _) hprod hsup hx'e hsh hacc' (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    C.hpool C.hpool' C.hout' C.ho rfl s₀ hs'D hs'σ hs'q hs'θ hround hproph hrest htbl
    hat.restTbl hat.dirty hthPriv C.hbj (hat.tkFree.mono_left (tkn_subset_of_join hjx))
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩

theorem proof_ftd_own_copy (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ)
    (hxth : x.pool.th.val (μ a) = some (μ • (Q, e))) (hP : μ a ∉ x.priv)
    (_hσl : μ a ∈ σl.th.dom) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) :=
  absurd (C.hat.thPriv (FMap.mem_dom_of_eq_some hxth)) hP

end

end SSA.Vf590ad4c.SC.Pool
