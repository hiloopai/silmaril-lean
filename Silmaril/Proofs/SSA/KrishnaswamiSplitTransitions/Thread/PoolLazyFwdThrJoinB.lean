module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrJoinB.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdThrJoinA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBaseA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrJoinB.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (ftj_filter_erase ftj_prod_join)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at ftf_shown_eq)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftj_own (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjAt M sem E fz own G Rs F τz d Jr fun θ pre x a _ =>
      x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) ≠ none := by
  intro H θ pre gh x D σr σr' q q' B N a pq z l acc hC hat hfit hb hacc hMv hF hB htk _hst hJ ho
    hkp ho'
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT =>
  cases hn with
  | join =>
  cases hT with
  | join _ Q₀ _ hj0 hth0 hj0' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hplain hTr =>
  cases hTr with
  | join _ Q₁ _ hj1 hth1 hj1' =>
  rename_i s pp pp' T₀ κ p₀ g₀
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨hσo, hI⟩ := hat.ftb_inv hpool
  -- the two formulas of the handle are one
  have hQ : Q₀ = Q₁ := by
    have hsub : Sub pp ga := by
      have h := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
      rwa [Cfg.part_thr_of hs] at h
    have e0 := hdl_sub ((Sub.of_join_right hj0).trans hsub)
    have e1 := hdl_sub (Sub.of_join_right hj1)
    exact congrArg Excl.val (Option.some.inj (e0.symm.trans e1))
  subst hQ
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hμa : μ a = bd⁻¹ (θ a) := rfl
  -- the entry in the own table
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hC
  rw [← hμa] at he
  have hfix : bd (μ a) = μ a := fwd_own_fixed hat.toFwdAtW (μ a) (FMap.mem_dom_of_eq_some he)
  have hθa : θ a = μ a := by
    rw [← hfix, ← FinPerm.mul_apply, hbdμ]
  -- the entry, as the real table has it
  have hreal : (θ • σr).th.val (θ a) = some (θ • (Q₀, ThrE.stopped pq)) :=
    FMap.smul_val_of_some θ hth1
  have hbdval : (bd • x.pool).th.val (θ a) = some (bd • e) := by
    rw [hθa]
    have := FMap.smul_val_of_some bd he
    rwa [hfix] at this
  have hown_dom : θ a ∈ (bd • x.pool).th.dom := FMap.mem_dom_of_eq_some hbdval
  have hbt := hat.tbl.th (θ a)
  change (θ • σr).th.val (θ a) = _ at hbt
  rw [ite_eq_left hown_dom] at hbt
  have hcond : θ a ∈ x.priv ∨ θ a ∈ σl.th.dom := by
    by_contra hc
    rw [ite_eq_right hc, hreal] at hbt
    cases hbt
  rw [ite_eq_left hcond, hbdval, hreal] at hbt
  have he' : e = μ • (Q₀, ThrE.stopped pq) := by
    rw [hμ, mul_smul, Option.some.inj hbt, inv_smul_smul]
  subst he'
  have hthx : x.pool.th.val (μ • a) = some (μ • Q₀, ThrE.stopped (μ • pq)) := he
  -- the thread in the lazy rest
  have hpl : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.join, μ • a⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • pp) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  have hj0μ : Join (μ • p₀) (hdl W (μ • a) (μ • Q₀)) (μ • pp) := by
    have := NomSepAlg.join_smul μ hj0
    rwa [smul_hdl] at this
  have hj0'μ := NomSepAlg.join_smul μ hj0'
  have hTl : TAct sem x.pool.toTbl (μ • pp) (.join (μ • a) (μ • pq))
      (x.pool.toTbl.thDel (μ • a)) (μ • pp') :=
    TAct.join (μ • a) (μ • Q₀) (μ • pq) hj0μ hthx hj0'μ
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s) ∅
      (supp (μ • pq)) ((x.pool.withTbl (x.pool.toTbl.thDel (μ • a))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pp')) :=
    Step.join htx hTl
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real move again
  have hbs' : BStep M sem ρ s ∅ (supp pq) (.node (.join a pq)) (ρ.setThr s (κ PUnit.unit) pp') :=
    BStep.node hs NodeOf.join (TAct.join (T := T₀) a Q₀ pq hj0 hth0 hj0')
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ (supp pq) (.node (.join a pq)) acc
      (ρ.setThr s (κ PUnit.unit) pp', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  have hMv0 : Move sem σr ga (.node (.join a pq)) (σr.withTbl (σr.toTbl.thDel a)) ga' :=
    Move.node (EAct.node hplain (TAct.join a Q₀ pq hj1 hth1 hj1')) hnew
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  have hσth := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).2
  have hpqs : Supports (↑s₀ : Set 𝔸) pq := fun π hπ => by
    have h1 := congrArg Prod.snd (FMap.supports_val hσth hth1 π hπ)
    change ThrE.stopped (π • pq) = ThrE.stopped pq at h1
    exact ThrE.stopped.inj h1
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs' hs₀ρ
  have hgiv : (MvLbl.node (Lbl.join a pq) : MvLbl 𝔸 W Fml Y).given = supp pq := rfl
  rw [hgiv, Finset.union_empty, Finset.union_eq_left.2 (supp_subset hpqs)] at hρ's
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) := hMv0.supports hs₀σ
    (Finset.union_subset (Finset.singleton_subset_iff.2
      (FMap.dom_subset_of_supports hσth (FMap.mem_dom_of_eq_some hth1))) (supp_subset hpqs))
  have hgas : Supports (↑s₀ : Set 𝔸) ga' := Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) pp', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp pq ∪ supp z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ supp (μ • pq) ∪ supp zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
  have hN' : supp (μ • pq) ⊆ x.seen ∪ ∅ := by
    rw [Finset.union_empty]
    have h1 := FMap.supports_val (Tbl.supports_iff.1 (Cfg.supports_tbl hI.seenPool)).2 hthx
    refine supp_subset (fun π hπ => ?_)
    have h2 := congrArg Prod.snd (h1 π hπ)
    change ThrE.stopped (π • μ • pq) = ThrE.stopped (μ • pq) at h2
    exact ThrE.stopped.inj h2
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.thDel a)) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  have hdl0 : Disjoint (∅ : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) := Finset.disjoint_empty_left _
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he1 : bd • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • pp') =
      θ • (κ PUnit.unit, pp') := by
    refine Prod.ext ?_ ?_
    · exact (smul_smul bd μ _).trans (by rw [hbdμ]; rfl)
    · exact (smul_smul bd μ pp').trans (by rw [hbdμ]; rfl)
  set σ₂' : Cfg 𝔸 S W Fml Y := (x.pool.withTbl (x.pool.toTbl.thDel (μ • a))).setThr (μ s)
    ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pp') with hσ₂'
  have hpool' : (θ • ρ.setThr s (κ PUnit.unit) pp').pool = (bd • σ₂').pool := by
    show θ • (ρ.pool.insert s (κ PUnit.unit, pp')) = bd • (x.pool.pool.insert (μ s)
      ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • pp'))
    rw [FMap.smul_insert, FMap.smul_insert, hpl, hbdμs, he1]
  have hμθ : μ • a = θ a := hθa.symm
  have hnd : θ a ∉ (bd • σ₂').th.dom := fun h => by
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 h
    have h0 : (bd • σ₂').th.val (θ a) = none := by
      show ((x.pool.th.erase (μ • a)).val (bd⁻¹ (θ a))).map _ = none
      rw [← hμa]
      show ((x.pool.th.erase (μ • a)).val (μ • a)).map _ = none
      rw [FMap.val_erase_self]
      rfl
    rw [h0] at hv
    cases hv
  have hth' : ∀ n, n ≠ θ a → σ₂'.th.val n = x.pool.th.val n := fun n hn => by
    show (x.pool.th.erase (μ • a)).val n = _
    rw [FMap.val_erase_of_ne _ (by rw [hμθ]; exact hn)]
  have hthr' : ∀ n, n ≠ θ a →
      (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl.th.val n = (θ • σr).toTbl.th.val n :=
    fun n hn => by
      show (θ • (σr.toTbl.thDel a)).th.val n = _
      rw [Tbl.smul_thDel]
      exact FMap.val_erase_of_ne _ hn
  have hproph : ∀ k' : Part 𝔸 W Fml, ∀ (σ₃ : Cfg 𝔸 S W Fml Y) (g₃ : Part 𝔸 W Fml),
      Proph pre (⟨σ₃, g₃, x.env, x.wait, x.priv, x.bound, x.seen, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := fun k' σ₃ g₃ =>
    ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  by_cases hpv : μ • a ∈ x.priv
  · -- an entry that the rest made: plain
    obtain ⟨g₁', hprod, hg⟩ := ftj_prod_join (c' := (fun r => μ • κ (μ⁻¹ • r)) PUnit.unit)
      hI.prodOk htx hthx hj0μ hj0'μ
    set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
      ⟨σ₂', g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
    have hx'' : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
        x.park⟩ := by
      rw [Finset.union_empty, Finset.union_empty]
      rfl
    have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
      refine ftf_shown_eq (B := ∅) rfl (Finset.union_empty _).symm
        (Finset.disjoint_empty_left _) ?_
      exact stripTok_eq_of_join hg rfl (by rw [tkn_hdl]; exact Finset.singleton_subset_iff.2 hpv)
    have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) pp') := by
      refine ⟨hpool', hat.rest.tok, hat.rest.out, ?_⟩
      obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun b => (((x.pool.th.erase (μ • a)).val b).map fun e => e.2.part).getD emp)
        ((x.pool.th.erase (μ • a)).dom.filter fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) ph
      rw [ftj_filter_erase _ _ _ (fun h => h.1 hpv)]
      refine hph.congr fun b hb => ?_
      have hba : b ≠ μ • a := fun e => (Finset.mem_filter.1 hb).2.1 (e ▸ hpv)
      rw [FMap.val_erase_of_ne _ hba]
    have hpvθ : θ a ∈ x.priv := hμθ ▸ hpv
    have htbl : BackTbl bd ∅ σl x' ((θ • ρ.setThr s (κ PUnit.unit) pp').withTbl
        (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) := by
      refine ftf_backTbl_update_at hat.tbl (ℓ := θ a) (hθa ▸ hfix) (fun n _ => rfl) hth'
        (fun n _ => Iff.rfl) (fun n _ => Iff.rfl) (fun n _ => Iff.rfl) (fun n _ => rfl) hthr'
        (hat.tbl.lk (θ a)) ?_
      show (θ • (σr.toTbl.thDel a)).th.val (θ a) = _
      rw [thDel_smul_self, ite_eq_right hnd]
      by_cases hk : θ a ∈ (∅ : Finset 𝔸) ∨ θ a ∈ x.park.2.1.dom
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk, FMap.val_eq_none (fun h => Finset.disjoint_left.1 (fwd_priv_apart hat.toFwdAtW) hpvθ
          (Finset.mem_union_right _ h))]
    have hthPriv : x'.pool.th.dom ⊆ x'.priv := fun b hb => by
      have h1 : b ∈ (x.pool.th.erase (μ • a)).dom := hb
      rw [FMap.dom_erase] at h1
      exact hat.thPriv (Finset.mem_of_mem_erase h1)
    have htk' : Disjoint (tkn g₁') x.env.free := hat.tkFree.mono_left (tkn_mono (Sub.of_join_left hg))
    obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl) (k₀ := emp)
      (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s) (B' := ∅) (N' := supp (μ • pq))
      H hat hfit hrm hMv0 hF hB hFl OwnKind.plain hstl hna (join_emp _) (join_emp _) hprod
      (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) hx'' hsh
      hacc' hN' hdl0 hpool (hkp hpool) (ho' (hkp hpool)) ho rfl s₀ hs'D hσ's hq's hs'θ hround
      (hproph _ _ _) hrest htbl hat.restTbl hat.dirty hthPriv hbj htk'
    exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩
  · -- a private copy: there is none (`thPriv`)
    exact absurd (hat.thPriv (FMap.mem_dom_of_eq_some hthx)) hpv

theorem proof_ftj_priv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjPrivOk M sem E fz own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N a pq z l acc hC =>
    proof_ftj_own E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N a pq z l acc hC.1

theorem proof_ftj_copy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjCopyOk M sem E fz own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N a pq z l acc hC =>
    proof_ftj_own E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N a pq z l acc hC.1

end

end SSA.Vf590ad4c.SC.Pool
