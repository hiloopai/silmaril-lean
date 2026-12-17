module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrForkA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrFork.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.Vf0941925.SC.Pool (ftf_fork_prod ftf_strip_fork ftf_shown_eq ftf_backTbl_update_at)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrForkOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrForkOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hJ ho
    hkp ho'
  obtain ⟨a, Q, rfl⟩ := hP
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node _ hn _ => cases hn
  | fork ht hPr hpc hsplit hap hao hT₀ =>
  cases hT₀ with
  | fork _ _ _ hjh =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl _ => exact hpl.elim
  | fork _ _ hT hrt =>
  cases hT with
  | fork _ _ hσa hgh =>
  rename_i s P p pc pp pp' T₀ κ hT₀a g₁
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  obtain ⟨hxp, hxg, hxe, -, -, -, -, hxk⟩ := LzSt.supports_iff.1 hxs
  obtain ⟨-, -, -, hxfree, -⟩ := LibSt.supports_iff.1 hxe
  -- the real thread is in the rest: the phase is after the result of the round is taken
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some ht
    rw [h] at hm
    simp [FMap.empty] at hm
  -- a name fresh on the lazy side
  have haD : a ∉ D := fun h => Finset.disjoint_left.1 hB (Finset.mem_singleton_self a)
    (Finset.mem_union_left _ h)
  obtain ⟨a', ha'⟩ := Infinite.exists_notMem_finset (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪
    D.image θ ∪ (pre.map Prod.fst).toFinset ∪ (pre.map Prod.snd).toFinset)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at ha'
  obtain ⟨⟨⟨⟨ha'Dl, ha'z⟩, ha'D⟩, ha'f⟩, ha's⟩ := ha'
  set θ' : FinPerm 𝔸 := FinPerm.swap (θ a) a' * θ with hθ'
  have hθ'a : θ' a = a' := by simp [hθ']
  have hag : ∀ b ∈ D, θ' b = θ b := fun b hb => by
    rw [hθ', FinPerm.mul_apply]
    refine FinPerm.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ha'D b hb e)
    exact haD ((θ.toPerm.injective e) ▸ hb)
  have hat' := fwdAt_reperm hat hag
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hbda : bd a' = a' := bdPerm_apply_of
    (fun b hb e => ha'f (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
    (fun b hb e => ha's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
  set μ : FinPerm 𝔸 := bd⁻¹ * θ' with hμ
  have hbdμ : bd * μ = θ' := by rw [hμ, mul_inv_cancel_left]
  have hμa : μ a = a' := by
    rw [hμ, FinPerm.mul_apply, hθ'a, FinPerm.inv_apply_of_fixes hbda]
  have hμinv : μ⁻¹ a' = a := by rw [← hμa, FinPerm.inv_apply_self]
  -- the lazy rest is the real rest renamed by `μ`, at the threads and the tokens
  have hpl : bd • x.pool.pool = θ' • ρ.pool := hat'.rest.pool.symm
  have htl : bd • x.pool.tok = θ' • ρ.tok := hat'.rest.tok.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have hxtok : x.pool.tok = μ • ρ.tok := by
    rw [hμ, mul_smul, ← htl, inv_smul_smul]
  have htl' := Cfg.pool_smul_node μ ht
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.fork, μ • (P, Q)⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact htl'
  -- the new id is fresh in the lazy rest
  have hids := Cfg.ids_subset hxp
  have hapl : a' ∉ x.pool.pool.dom := fun h => ha'Dl (hids (Finset.mem_union_left _ h))
  have haol : a' ∉ x.pool.out.dom := fun h => ha'Dl (hids (Finset.mem_union_right _ h))
  have hxthD : x.pool.th.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hxp)).2
  have hxlkD : x.pool.lk.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hxp)).1
  have hxth : x.pool.th.val a' = none := FMap.val_eq_none fun h => ha'Dl (hxthD h)
  have hxtk : tkn x.prod ⊆ Dl := tkn_subset_of_supports hxg
  have hatk : a' ∉ tkn x.prod := fun h => ha'Dl (hxtk h)
  have hzh : a' ∉ x.prod.2.1.dom := fun h => hatk (by simp [tkn, h])
  have hzr : a' ∉ x.prod.2.2.2.dom := fun h => hatk (by simp [tkn, h])
  -- the lazy fork
  have hjhl : Join (μ • pp) (hdl W a' (μ • Q)) (μ • pp') := by
    have := NomSepAlg.join_smul μ hjh
    rwa [smul_hdl, hμa] at this
  have hsplitl : Join (μ • pc) (μ • pp) (μ • p) := NomSepAlg.join_smul μ hsplit
  have hTl : TAct sem x.pool.toTbl (μ • pp) (.fork a' (μ • Q))
      (x.pool.toTbl.thIns a' (μ • Q, .running)) (μ • pp') := TAct.fork a' (μ • Q) hxth hjhl
  -- the product of the lazy rest, before and after
  have hph := hat'.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hprod := ftf_fork_prod (c₁ := (fun r => μ • κ (μ⁻¹ • r)) (Sum.inr PUnit.unit))
    (c₂ := (fun r => μ • κ (μ⁻¹ • r)) (Sum.inl a')) hprodx htx hsplitl hapl hxth hjhl hzh hzr
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s)
      {a'} {a'}
      ((((x.pool.setThr a' ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inr PUnit.unit)) (μ • pc)).withTbl
        (x.pool.toTbl.thIns a' (μ • Q, .running))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inl a')) (μ • pp')).setTok a' (μ • Q)) :=
    Step.fork htx (Precise.smul hsem μ hPr) (hsem μ P pc hpc) hsplitl hapl haol hTl hprodx hzr
  set σ₂' : Cfg 𝔸 S W Fml Y :=
    (((x.pool.setThr a' ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inr PUnit.unit)) (μ • pc)).withTbl
        (x.pool.toTbl.thIns a' (μ • Q, .running))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inl a')) (μ • pp')).setTok a' (μ • Q) with hσ₂'
  set g₁' : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1.insert a' ⟨μ • Q⟩, x.prod.2.2.1, x.prod.2.2.2.insert a' ⟨μ • Q⟩)
    with hg₁'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ {a'}, x.bound, x.seen ∪ {a'}, x.park⟩
    with hx'
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) :=
    ftf_shown_eq (B := {a'}) rfl rfl
      (Finset.disjoint_singleton_left.2 fun h => ha'Dl (hxlkD h)) (ftf_strip_fork hatk)
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real step again, and the move of the real environment
  have hbs : BStep M sem ρ s {a} {a} (.node (.fork a Q))
      (((ρ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a Q) :=
    BStep.fork ht hPr hpc hsplit hap hao (TAct.fork (T := T₀) a Q hT₀a hjh)
  have hMv0 : Move sem σr ga (.node (.fork a Q)) (σr.withTbl (σr.toTbl.thIns a (Q, .running)))
      ga' := Move.node (EAct.fork a Q (TAct.fork a Q hσa hgh) hrt) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) {a} {a} (.node (.fork a Q)) acc
      ((((ρ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a Q),
        ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat'.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.fork a Q) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty] at hρ's hl₀s
  have hsub : s₀ ⊆ s₀ ∪ {a} := Finset.subset_union_left
  have hσ's : Supports (↑(s₀ ∪ {a}) : Set 𝔸) (σr.withTbl (σr.toTbl.thIns a (Q, .running))) :=
    hMv0.supports (hs₀σ.mono (Finset.coe_subset.2 hsub)) (by
      have h := MvLbl.supports_iff.1 hl₀s
      exact h)
  have hos : Supports (↑(s₀ ∪ {a}) : Set 𝔸) o := hs₀o.mono (Finset.coe_subset.2 hsub)
  have hgas : Supports (↑(s₀ ∪ {a}) : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hos) hbj
  have hq's : Supports (↑(s₀ ∪ {a}) : Set 𝔸)
      (((((ρ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a Q),
        ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hos π hπ))
  have hs'D : s₀ ∪ {a} ⊆ D ∪ {a} ∪ supp (𝔸 := 𝔸) z.1 := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀D hb))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
  have hs'θ : ∀ b ∈ s₀ ∪ {a}, θ' b ∈ Dl ∪ {a'} ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
    · rw [Finset.mem_singleton.1 hb, hθ'a]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  -- the clauses of the relation after that depend on the kind
  have hround : RoundPool τz (θ' • σr.withTbl (σr.toTbl.thIns a (Q, .running))) σl :=
    ⟨hat'.round.pool, hat'.round.out, hat'.round.tok, hat'.round.rest⟩
  have hproph : Proph pre x' := by
    refine ⟨hat'.proph.wait, fun b hb h => ?_, hat'.proph.nodup, hat'.proph.apart, hat'.proph.made⟩
    rcases Finset.mem_union.1 h with h | h
    · exact hat'.proph.seen b hb h
    · exact ha's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, Finset.mem_singleton.1 h⟩))
  have hsd : a' ∉ x.pool.th.dom := fun h => ha'Dl (hxthD h)
  have hbdμs : bd (μ s) = θ' s := by rw [← FinPerm.mul_apply, hbdμ]
  have he1 : bd • (((fun r => μ • κ (μ⁻¹ • r)) (Sum.inr PUnit.unit) :
      Tree (thrSigF 𝔸 Fml S).R Y), μ • pc) = θ' • (κ (Sum.inr PUnit.unit), pc) := by
    show (bd • (μ • κ (μ⁻¹ • Sum.inr PUnit.unit)), bd • (μ • pc)) =
      (θ' • κ (Sum.inr PUnit.unit), θ' • pc)
    rw [smul_smul, smul_smul, hbdμ]
    rfl
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) (Sum.inl a') :
      Tree (thrSigF 𝔸 Fml S).R Y), μ • pp') = θ' • (κ (Sum.inl a), pp') := by
    show (bd • (μ • κ (μ⁻¹ • Sum.inl a')), bd • (μ • pp')) = (θ' • κ (Sum.inl a), θ' • pp')
    rw [smul_smul, smul_smul, hbdμ]
    refine congrArg (fun r => (θ' • κ r, θ' • pp')) ?_
    show Sum.inl (μ⁻¹ a') = Sum.inl a
    rw [hμinv]
  have hrest : BackPool bd σl x'
      (θ' • (((ρ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a Q)) := by
    refine ⟨?_, ?_, hat'.rest.out, ?_⟩
    · show θ' • ((ρ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).insert s (κ (Sum.inl a), pp')) =
        bd • ((x.pool.pool.insert a' ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inr PUnit.unit), μ • pc)).insert
          (μ s) ((fun r => μ • κ (μ⁻¹ • r)) (Sum.inl a'), μ • pp'))
      rw [FMap.smul_insert, FMap.smul_insert, FMap.smul_insert, FMap.smul_insert, hθ'a, hbda, hpl,
        hbdμs, he1, he2]
    · show θ' • (ρ.tok.insert a Q) = bd • (x.pool.tok.insert a' (μ • Q))
      rw [FMap.smul_insert, FMap.smul_insert, hθ'a, hbda, htl, smul_smul, hbdμ]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat'.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun b => (((x.pool.th.insert a' (μ • Q, .running)).val b).map
          fun e => e.2.part).getD emp)
        ((x.pool.th.insert a' (μ • Q, .running)).dom.filter
          fun b => b ∉ x.priv ∪ {a'} ∧ b ∉ σl.th.dom) ph
      rw [FMap.dom_insert, Finset.filter_insert, ite_eq_right (by simp)]
      have hfe : x.pool.th.dom.filter (fun b => b ∉ x.priv ∪ {a'} ∧ b ∉ σl.th.dom) =
          x.pool.th.dom.filter (fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) := by
        refine Finset.filter_congr fun b hb => ?_
        have hba : b ≠ a' := fun e => hsd (e ▸ hb)
        simp [hba]
      rw [hfe]
      refine hph.congr fun b hb => ?_
      have hba : b ≠ a' := fun e => hsd (e ▸ (Finset.mem_filter.1 hb).1)
      rw [FMap.val_insert_of_ne _ hba]
  -- the real table after: the own table at the new id, renamed
  have hσrlk : σr.lk.val a = none := FMap.val_eq_none fun h => haD
    (FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hat.knownR.pool)).1 h)
  have hσllk : σl.lk.val a' = none := FMap.val_eq_none fun h => ha'Dl
    (FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hat.knownL.pool)).1 h)
  have hpkl : a' ∉ x.park.2.2.1.dom := fun h => ha'Dl (tkn_subset_of_supports hxk (by simp [tkn, h]))
  have htbl : BackTbl bd ∅ σl x'
      ((θ' • (((ρ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a
        Q)).withTbl (θ' • σr.withTbl (σr.toTbl.thIns a (Q, .running))).toTbl) := by
    refine ftf_backTbl_update_at hat'.tbl hbda (fun n _ => rfl)
      (fun n hn => FMap.val_insert_of_ne _ hn _)
      (fun n hn => by
        show n ∈ x.priv ∪ {a'} ↔ n ∈ x.priv
        simp [hn])
      (fun n _ => Iff.rfl) (fun n _ => Iff.rfl) (fun n _ => rfl)
      (fun n hn => by
        show (θ' • (σr.toTbl.thIns a (Q, .running))).th.val n = (θ' • σr.toTbl).th.val n
        rw [Tbl.smul_thIns, hθ'a]
        exact FMap.val_insert_of_ne _ hn _) ?_ ?_
    · have h1 : (bd • x'.pool).lk.val a' = none := by
        show (bd • x.pool.lk).val a' = none
        rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hbda,
          FMap.val_eq_none (fun h => ha'Dl (hxlkD h))]
        rfl
      have h2 : (θ' • σr.toTbl).lk.val a' = none := by
        show (θ' • σr.lk).val a' = none
        rw [← hθ'a, FMap.smul_val_apply, hσrlk]
        rfl
      show (θ' • σr.toTbl).lk.val a' = _
      rw [h2, h1]
      dsimp only
      rw [hσllk]
      exact (ite_self _).symm
    · have hρx : (bd • (x.pool.th.insert a' (μ • Q, ThrE.running))).val a' =
          some (θ' • Q, .running) := by
        have := FMap.smul_val_of_some bd (FMap.val_insert_self x.pool.th a' (μ • Q, ThrE.running))
        rw [hbda] at this
        rw [this]
        show some (bd • μ • Q, bd • ThrE.running) = _
        rw [smul_smul, hbdμ]
        rfl
      show (θ' • (σr.toTbl.thIns a (Q, .running))).th.val a' = _
      rw [Tbl.smul_thIns, hθ'a]
      show ((θ' • σr.toTbl).th.insert a' (θ' • (Q, ThrE.running))).val a' = _
      rw [FMap.val_insert_self]
      show _ = if a' ∈ (bd • (x.pool.th.insert a' (μ • Q, ThrE.running))).dom then _ else _
      rw [ite_eq_left (by rw [FMap.hdom, hρx]; simp),
        ite_eq_left (Or.inl (Finset.mem_union_right _ (Finset.mem_singleton_self _)))]
      exact hρx.symm
  -- the private copies: the own table has the same locks and one new thread, of `priv`
  have hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x'.park) := by
    intro ℓ R p hl hnp
    rcases hat'.dirty ℓ R p hl (fun h => hnp (Finset.mem_union_left _ h)) with
      h | ⟨ℓ', R', p', h1, h2, h3⟩ | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ℓ', R', p', h1, fun h => ?_, h3⟩)
      rcases Finset.mem_union.1 h with h | h
      · exact h2 h
      · rw [Finset.mem_singleton.1 h] at h3
        exact ha'Dl (hxlkD (FMap.mem_dom_of_eq_some h3))
    · exact Or.inr (Or.inr h)
  have hdirtyTh : ∀ (b : 𝔸) (Q₁ : Fml) (p : Part 𝔸 W Fml),
      x'.pool.th.val b = some (Q₁, .stopped p) → b ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop b p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) := by
    intro b Q₁ p hb hnp
    have hba : b ≠ a' := fun e => hnp (Finset.mem_union_right _ (Finset.mem_singleton.2 e))
    have hb' : x.pool.th.val b = some (Q₁, .stopped p) := by
      rw [← FMap.val_insert_of_ne x.pool.th hba (μ • Q, ThrE.running)]
      exact hb
    exact hat'.dirtyTh b Q₁ p hb' (fun h => hnp (Finset.mem_union_left _ h))
  -- the tokens of the lazy side: one new, at a name that is no stand-in of the liberal environment
  have htk' : Disjoint (tkn g₁') x.env.free := by
    refine Finset.disjoint_left.2 fun b hb hbf => ?_
    have hb' : b = a' ∨ b ∈ tkn x.prod := by
      by_cases hba : b = a'
      · exact Or.inl hba
      · right
        have e : tkn g₁' = insert a' x.prod.2.1.dom ∪ x.prod.2.2.1.dom ∪
            insert a' x.prod.2.2.2.dom := by
          simp only [g₁', tkn, FMap.dom_insert]
        rw [e] at hb
        simp only [tkn, Finset.mem_union, Finset.mem_insert, hba, false_or] at hb ⊢
        exact hb
    rcases hb' with rfl | hb'
    · exact ha'Dl (hxfree hbf)
    · exact Finset.disjoint_left.1 hat'.tkFree hb' hbf
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat'.env]
    exact H.fEq θ' hat'.fixG o.env (hacc h)
  have hdl : Disjoint ({a'} : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    Finset.disjoint_singleton_left.2 (by simp [ha'Dl, ha'z])
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
    (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s) (B' := {a'})
    (N' := {a'}) H hat' hfit hrm hMv0 hF hB hFl OwnKind.plain hstl hna (join_emp _) (join_emp _)
    hprod (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) rfl
    hsh hacc' Finset.subset_union_right hdl hpool (hkp hpool) (ho' (hkp hpool)) ho rfl
    (s₀ ∪ {a}) hs'D hσ's hq's hs'θ hround hproph hrest htbl hat'.restTbl hdirty hdirtyTh hbj htk'
  exact ⟨θ', pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b hb _ => hag b hb, hat''⟩

end SSA.V96c4f21a.SC.Pool
