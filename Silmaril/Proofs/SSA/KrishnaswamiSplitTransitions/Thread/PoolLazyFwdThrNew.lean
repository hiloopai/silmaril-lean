module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrNew.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrNewA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInv.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrNew.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (ftn_newlock_prod ftn_shown_eq ftn_strip_newlock)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrNewlockOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrNewlockOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hstv hJ
    ho hkp ho'
  obtain ⟨ℓ, R, r, rfl⟩ := hP
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node ht hn hT₀ =>
  cases hn
  have hMv0 := hMv
  cases hMv0 with
  | node hE hnew =>
  cases hE with
  | node _ hT =>
  cases hT with
  | newlock _ _ _ hPrE hσlk hrE hjE1 hjE2 =>
  cases hT₀ with
  | newlock _ _ _ hPr _ hr hj1 hj2 =>
  rename_i s p p' T₀ κ _ p₀E p₀ hT0lk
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
  have hℓD : ℓ ∉ D := fun h => Finset.disjoint_left.1 hB (Finset.mem_singleton_self ℓ)
    (Finset.mem_union_left _ h)
  obtain ⟨ℓ', hℓ'⟩ := Infinite.exists_notMem_finset (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪
    D.image θ ∪ (pre.map Prod.fst).toFinset ∪ (pre.map Prod.snd).toFinset)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hℓ'
  obtain ⟨⟨⟨⟨hℓ'Dl, hℓ'z⟩, hℓ'D⟩, hℓ'f⟩, hℓ's⟩ := hℓ'
  set θ' : FinPerm 𝔸 := FinPerm.swap (θ ℓ) ℓ' * θ with hθ'
  have hθ'ℓ : θ' ℓ = ℓ' := by simp [hθ']
  have hag : ∀ b ∈ D, θ' b = θ b := fun b hb => by
    rw [hθ', FinPerm.mul_apply]
    refine FinPerm.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => hℓ'D b hb e)
    exact hℓD ((θ.toPerm.injective e) ▸ hb)
  have hat' := fwdAt_reperm hat hag
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hbdℓ : bd ℓ' = ℓ' := bdPerm_apply_of
    (fun b hb e => hℓ'f (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
    (fun b hb e => hℓ's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
  set μ : FinPerm 𝔸 := bd⁻¹ * θ' with hμ
  have hbdμ : bd * μ = θ' := by rw [hμ, mul_inv_cancel_left]
  have hμℓ : μ ℓ = ℓ' := by
    rw [hμ, FinPerm.mul_apply, hθ'ℓ, FinPerm.inv_apply_of_fixes hbdℓ]
  have hμinv : μ⁻¹ ℓ' = ℓ := by rw [← hμℓ, FinPerm.inv_apply_self]
  -- the lazy rest is the real rest renamed by `μ`, at the threads
  have hpl : bd • x.pool.pool = θ' • ρ.pool := hat'.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htl' := Cfg.pool_smul_node μ ht
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.newlock, μ • R⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact htl'
  -- the new lock is fresh in the lazy rest
  have hxthD : x.pool.th.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hxp)).2
  have hxlkD : x.pool.lk.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hxp)).1
  have hxlk : x.pool.lk.val ℓ' = none := FMap.val_eq_none fun h => hℓ'Dl (hxlkD h)
  have hxtk : tkn x.prod ⊆ Dl := tkn_subset_of_supports hxg
  have hℓtk : ℓ' ∉ tkn x.prod := fun h => hℓ'Dl (hxtk h)
  have hzc : ℓ' ∉ x.prod.2.2.1.dom := fun h => hℓtk (by simp [tkn, h])
  -- the lazy `newlock`
  have hj1l : Join (μ • r) (μ • p₀) (μ • p) := NomSepAlg.join_smul μ hj1
  have hj2l : Join (μ • p₀) (cell W ℓ' (LCell.full false (μ • R))) (μ • p') := by
    have := NomSepAlg.join_smul μ hj2
    rw [smul_cell, hμℓ] at this
    exact this
  have hTl : TAct sem x.pool.toTbl (μ • p) (.newlock ℓ' (μ • R) (μ • r))
      (x.pool.toTbl.lkIns ℓ' (μ • R, .free (μ • r))) (μ • p') :=
    TAct.newlock ℓ' (μ • R) (μ • r) (Precise.smul hsem μ hPr) hxlk (hsem μ R r hr) hj1l hj2l
  -- the product of the lazy rest, before and after
  have hph := hat'.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set σ₂' : Cfg 𝔸 S W Fml Y :=
    (x.pool.withTbl (x.pool.toTbl.lkIns ℓ' (μ • R, .free (μ • r)))).setThr (μ s)
      ((fun r => μ • κ (μ⁻¹ • r)) ℓ') (μ • p') with hσ₂'
  have hprod : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) σ₂'.slots
      ((x.prod.1, x.prod.2.1, x.prod.2.2.1.insert ℓ' (LCell.full false (μ • R)), x.prod.2.2.2) :
        Part 𝔸 W Fml) :=
    ftn_newlock_prod hprodx htx hxlk hj1l hj2l hzc
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s)
      {ℓ'} {ℓ'} σ₂' :=
    Step.newlock htx hTl
  set g₁' : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert ℓ' (LCell.full false (μ • R)), x.prod.2.2.2)
    with hg₁'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ {ℓ'}, x.bound, x.seen ∪ {ℓ'}, x.park⟩
    with hx'
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) :=
    ftn_shown_eq (ℓ := ℓ') (e := (μ • R, .free (μ • r))) rfl rfl
      (fun h => hℓ'Dl (hxlkD h)) (ftn_strip_newlock hℓtk)
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real step again, and the move of the real environment
  have hbs : BStep M sem ρ s {ℓ} {ℓ} (.node (.newlock ℓ R r)) (ρ.setThr s (κ ℓ) p') :=
    BStep.node ht NodeOf.newlock (TAct.newlock (T := T₀) ℓ R r hPr hT0lk hr hj1 hj2)
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) {ℓ} {ℓ} (.node (.newlock ℓ R r)) acc
      (ρ.setThr s (κ ℓ) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat'.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.newlock ℓ R r) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty] at hρ's hl₀s
  have hsub : s₀ ⊆ s₀ ∪ {ℓ} := Finset.subset_union_left
  have hσ's : Supports (↑(s₀ ∪ {ℓ}) : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))) :=
    hMv.supports (hs₀σ.mono (Finset.coe_subset.2 hsub)) (by
      have h := MvLbl.supports_iff.1 hl₀s
      exact h)
  have hos : Supports (↑(s₀ ∪ {ℓ}) : Set 𝔸) o := hs₀o.mono (Finset.coe_subset.2 hsub)
  have hgas : Supports (↑(s₀ ∪ {ℓ}) : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hos) hbj
  have hq's : Supports (↑(s₀ ∪ {ℓ}) : Set 𝔸)
      ((ρ.setThr s (κ ℓ) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hos π hπ))
  have hs'D : s₀ ∪ {ℓ} ⊆ D ∪ {ℓ} ∪ supp (𝔸 := 𝔸) z.1 := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀D hb))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
  have hs'θ : ∀ b ∈ s₀ ∪ {ℓ}, θ' b ∈ Dl ∪ {ℓ'} ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
    · rw [Finset.mem_singleton.1 hb, hθ'ℓ]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  -- the clauses of the relation after that depend on the kind
  have hround : RoundPool τz (θ' • σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))) σl :=
    ⟨hat'.round.pool, hat'.round.out, hat'.round.tok, hat'.round.rest⟩
  have hproph : Proph pre x' := by
    refine ⟨hat'.proph.wait, fun b hb h => ?_, hat'.proph.nodup, hat'.proph.apart, hat'.proph.made⟩
    rcases Finset.mem_union.1 h with h | h
    · exact hat'.proph.seen b hb h
    · exact hℓ's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, Finset.mem_singleton.1 h⟩))
  have hsd : ℓ' ∉ x.pool.th.dom := fun h => hℓ'Dl (hxthD h)
  have hbdμs : bd (μ s) = θ' s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) ℓ' : Tree (thrSigF 𝔸 Fml S).R Y), μ • p') =
      θ' • (κ ℓ, p') := by
    show (bd • (μ • κ (μ⁻¹ • ℓ')), bd • (μ • p')) = (θ' • κ ℓ, θ' • p')
    rw [smul_smul, smul_smul, hbdμ]
    refine congrArg (fun r => (θ' • κ r, θ' • p')) ?_
    exact hμinv
  have hrest : BackPool bd σl x' (θ' • ρ.setThr s (κ ℓ) p') := by
    refine ⟨?_, hat'.rest.tok, hat'.rest.out, ?_⟩
    · show θ' • (ρ.pool.insert s (κ ℓ, p')) =
        bd • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) ℓ', μ • p'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl, hbdμs, he2]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat'.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun b => ((x.pool.th.val b).map fun e => e.2.part).getD emp)
        (x.pool.th.dom.filter fun b => b ∉ x.priv ∪ {ℓ'} ∧ b ∉ σl.th.dom) ph
      have hfe : x.pool.th.dom.filter (fun b => b ∉ x.priv ∪ {ℓ'} ∧ b ∉ σl.th.dom) =
          x.pool.th.dom.filter (fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) := by
        refine Finset.filter_congr fun b hb => ?_
        have hba : b ≠ ℓ' := fun e => hsd (e ▸ hb)
        simp [hba]
      rw [hfe]
      exact hph
  -- the real table after: the own table at the new lock, renamed
  have hnth : ℓ' ∉ (bd • x.pool).th.dom := by
    rw [FMap.hdom, not_not]
    show (x.pool.th.val (bd⁻¹ ℓ')).map _ = none
    rw [FinPerm.inv_apply_of_fixes hbdℓ, FMap.val_eq_none hsd]
    rfl
  have htbl : BackTbl bd ∅ σl x'
      ((θ' • ρ.setThr s (κ ℓ) p').withTbl
        (θ' • σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).toTbl) := by
    refine ftf_backTbl_update_at hat'.tbl hbdℓ
      (fun n hn => FMap.val_insert_of_ne _ hn _) (fun n _ => rfl)
      (fun n hn => by
        show n ∈ x.priv ∪ {ℓ'} ↔ n ∈ x.priv
        simp [hn])
      (fun n _ => Iff.rfl) (fun n _ => Iff.rfl)
      (fun n hn => by
        show (θ' • (σr.toTbl.lkIns ℓ (R, .free r))).lk.val n = (θ' • σr.toTbl).lk.val n
        rw [Tbl.smul_lkIns, hθ'ℓ]
        exact FMap.val_insert_of_ne _ hn _)
      (fun n _ => rfl) ?_ ?_
    · have h1 : (θ' • (σr.toTbl.lkIns ℓ (R, .free r))).lk.val ℓ' =
          some (θ' • ((R, .free r) : Fml × LockE (Part 𝔸 W Fml))) := by
        rw [Tbl.smul_lkIns, hθ'ℓ]
        exact FMap.val_insert_self _ _ _
      have h2 : (bd • x'.pool).lk.val ℓ' =
          some (θ' • ((R, .free r) : Fml × LockE (Part 𝔸 W Fml))) := by
        have := FMap.smul_val_of_some bd
          (FMap.val_insert_self x.pool.lk ℓ' (μ • ((R, .free r) : Fml × LockE (Part 𝔸 W Fml))))
        rw [hbdℓ, smul_smul, hbdμ] at this
        exact this
      have hmem : ℓ' ∈ x'.priv := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      show (θ' • (σr.toTbl.lkIns ℓ (R, .free r))).lk.val ℓ' = _
      rw [h1, h2]
      dsimp only
      rw [ite_eq_left (Or.inl hmem)]
    · have e : (bd • x'.pool).th = (bd • x.pool).th := rfl
      show (θ' • σr.toTbl).th.val ℓ' = _
      refine (hat'.tbl.th ℓ').trans ?_
      rw [e, ite_eq_right hnth, ite_eq_right hnth]
  -- the private copies: the own table has the same locks but the new one, of `priv`
  have hdirty : ∀ (ℓ₁ : 𝔸) (R₁ : Fml) (p₁ : Part 𝔸 W Fml), x'.pool.lk.val ℓ₁ = some (R₁, .free p₁) →
      ℓ₁ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ₁ p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ₂ : 𝔸) (R₂ : Fml) (p₂ : Part 𝔸 W Fml), ℓ₂ ∈ p₁.2.2.1.dom ∧ ℓ₂ ∉ x'.priv ∧
        x'.pool.lk.val ℓ₂ = some (R₂, .free p₂)) ∨
      ¬ Disjoint (tkn p₁) (tkn x'.park) := by
    intro ℓ₁ R₁ p₁ hl hnp
    have hne : ℓ₁ ≠ ℓ' := fun e => hnp (Finset.mem_union_right _ (Finset.mem_singleton.2 e))
    have hl' : x.pool.lk.val ℓ₁ = some (R₁, .free p₁) := by
      have h := hl
      change (x.pool.lk.insert ℓ' (μ • R, .free (μ • r))).val ℓ₁ = _ at h
      rwa [FMap.val_insert_of_ne _ hne] at h
    rcases hat'.dirty ℓ₁ R₁ p₁ hl' (fun h => hnp (Finset.mem_union_left _ h)) with
      h | ⟨ℓ₂, R₂, p₂, h1, h2, h3⟩ | h
    · exact Or.inl h
    · have hne2 : ℓ₂ ≠ ℓ' := fun e => hℓ'Dl (hxlkD (e ▸ FMap.mem_dom_of_eq_some h3))
      refine Or.inr (Or.inl ⟨ℓ₂, R₂, p₂, h1, fun h => ?_, ?_⟩)
      · rcases Finset.mem_union.1 h with h | h
        · exact h2 h
        · exact hne2 (Finset.mem_singleton.1 h)
      · show (x.pool.lk.insert ℓ' (μ • R, .free (μ • r))).val ℓ₂ = _
        rw [FMap.val_insert_of_ne _ hne2]
        exact h3
    · exact Or.inr (Or.inr h)
  have hthPriv : x'.pool.th.dom ⊆ x'.priv :=
    fun b hb => Finset.mem_union_left _ (hat'.thPriv (show b ∈ x.pool.th.dom from hb))
  -- the tokens of the lazy side: one new, at a name that is no stand-in of the liberal environment
  have htk' : Disjoint (tkn g₁') x.env.free := by
    refine Finset.disjoint_left.2 fun b hb hbf => ?_
    by_cases hba : b = ℓ'
    · subst hba
      exact hℓ'Dl (hxfree hbf)
    · have hb' : b ∈ tkn x.prod := by
        simp only [g₁', tkn, FMap.dom_insert, Finset.mem_union, Finset.mem_insert, hba,
          false_or] at hb ⊢
        exact hb
      exact Finset.disjoint_left.1 hat'.tkFree hb' hbf
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat'.env]
    exact H.fEq θ' hat'.fixG o.env (hacc h)
  have hdl : Disjoint ({ℓ'} : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    Finset.disjoint_singleton_left.2 (by simp [hℓ'Dl, hℓ'z])
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
    (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s) (B' := {ℓ'})
    (N' := {ℓ'}) H hat' hfit hrm hMv hF hB hFl OwnKind.plain hstl hna (join_emp _) (join_emp _)
    hprod (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) rfl
    hsh hacc' Finset.subset_union_right hdl hpool (hkp hpool) (ho' (hkp hpool)) ho rfl
    (s₀ ∪ {ℓ}) hs'D hσ's hq's hs'θ hround hproph hrest htbl hat'.restTbl hdirty hthPriv hbj htk'
  exact ⟨θ', pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b hb _ => hag b hb, hat''⟩

end

end SSA.Vf590ad4c.SC.Pool
