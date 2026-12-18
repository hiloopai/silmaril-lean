module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrAcqB.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrAcqB.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (fta_cell_fml fta_shown_eq_priv fta_tkn_of_strip)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fta_priv_ok (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaCaseOk M sem E fz own G Rs F τz d Jr
      (fun θ _ x ℓ _ => θ ℓ ∈ x.pool.lk.dom ∧ θ ℓ ∈ x.priv) := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk _hst hJ
    ho hkp ho'
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT =>
  cases hn with
  | acquire =>
  cases hT with
  | acquire _ cl _ hh hj hlT hj₁ hj' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT' =>
  cases hT' with
  | acquire _ cl' _ hh' hjR hlR hj₁R hjrR =>
  rename_i s p pa T₀ κ p₀ p₁ p₀R p₁R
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
  have hph := hat.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  set gL := (SSA.SC.Pool.Env.liberal M sem E F).part x.env with hgL
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  obtain ⟨hnl, hnp⟩ := hC
  set n : 𝔸 := θ ℓ with hn
  have hbdn : bd n = n := fta_fix_own hat.toFwdAtW hpool (Finset.mem_union_left _ hnl)
  have hμℓ : (μ • ℓ : 𝔸) = n := by
    show μ ℓ = n
    rw [hμ, FinPerm.mul_apply, FinPerm.inv_apply_of_fixes hbdn]
  -- the lazy thread
  have hpl' : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl', inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.acquire, μ • ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  -- the formula of the cell
  have hρp : Sub p ga := by
    have h := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
    rwa [Cfg.part_thr_of hs] at h
  have hfml : cl.fml = cl'.fml := fta_cell_fml hj hρp hjR
  -- the entry of the own table
  have hθlk : (θ • σr).lk.val n = some (θ • (cl'.fml, LockE.free r)) := FMap.smul_val_of_some θ hlR
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hnl
  have hbde : (bd • x.pool).lk.val n = some (bd • e) := by
    show (bd • x.pool.lk).val n = _
    rw [FMap.smul_val_fixed hbdn, he]; rfl
  have heθ : bd • e = θ • (cl'.fml, LockE.free r) := by
    have h := hat.tbl.lk n
    rw [hbde] at h
    simp only at h
    rw [ite_eq_left (Or.inl hnp)] at h
    have h' : (θ • σr).lk.val n = some (bd • e) := h
    rw [hθlk] at h'
    exact (Option.some.inj h').symm
  have he' : e = μ • (cl'.fml, LockE.free r) := by
    rw [hμ, mul_smul, ← heθ, inv_smul_smul]
  have hxlk : x.pool.lk.val (μ • ℓ) = some ((μ • cl).fml, .free (μ • r)) := by
    rw [hμℓ, he, he', LCell.smul_fml, hfml]; rfl
  -- the lazy step
  have hjl : Join (μ • p₀) (cell W (μ • ℓ) (μ • cl)) (μ • p) := by
    have h := NomSepAlg.join_smul μ hj; rw [smul_cell] at h; exact h
  have hj₁l : Join (μ • p₀) (cell W (μ • ℓ) ((μ • cl).setHeld true)) (μ • p₁) := by
    have h := NomSepAlg.join_smul μ hj₁; rw [smul_cell] at h; exact h
  have hj'l : Join (μ • p₁) (μ • r) (μ • pa) := NomSepAlg.join_smul μ hj'
  have hTA : TAct sem x.pool.toTbl (μ • p) (.acquire (μ • ℓ) (μ • r))
      (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held)) (μ • pa) :=
    TAct.acquire (μ • ℓ) (μ • cl) (μ • r) hh hjl hxlk hj₁l hj'l
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) gL (μ s) ∅ (supp (μ • r))
      ((x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pa)) :=
    Step.acquire htx hTA
  -- the product after
  have hpk : n ∉ x.park.2.2.1.dom := fun h => (hI.deadLk n h).1 hnl
  have hcf : CellFree n x.prod :=
    fta_cellFree_prod hsem hat.toFwdAtW hpool hfit hlR hbdn hpk
  have hts : Slot.thr (μ s) ∈ x.pool.slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
  obtain ⟨g₁', hprod0, hstrip, -⟩ := TAct.prodAt (σ := x.pool) (g := gL) hTA hI.prodOk hts
    (fun _ h => by cases h) (fun _ h => by cases h) (Cfg.part_thr_of htx)
    (fun a ha => by simp [Lbl.made] at ha)
    (fun ℓ' r' he' cz hcz => by
      cases he'
      rw [hμℓ] at hcz
      exact hcf cz hcz)
  set σ₂' : Cfg 𝔸 S W Fml Y :=
    (x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).setThr (μ s)
      ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pa) with hσ₂'
  have hprod : BigJoin ((σ₂'.setRest σ₂'.rest).part gL) (σ₂'.setRest σ₂'.rest).slots g₁' := by
    show BigJoin (σ₂'.part gL) σ₂'.slots g₁'
    have hts' : Slot.thr (μ s) ∈
        (x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).slots :=
      Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
    rw [hσ₂', Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts']
    exact hprod0
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
  have hx'eq : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
      x.park⟩ := by
    rw [Finset.union_empty, Finset.union_empty]
  have hnp' : μ • ℓ ∈ x.priv := hμℓ ▸ hnp
  have hnl' : μ • ℓ ∈ x.pool.lk.dom := hμℓ ▸ hnl
  have hx'lk : ∀ m, m ≠ μ • ℓ → x'.pool.lk.val m = x.pool.lk.val m := fun m hm =>
    FMap.val_insert_of_ne _ hm _
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
    refine fta_shown_eq_priv (n := μ • ℓ) hx'lk ?_ rfl hnp' hstrip
    show (x.pool.lk.insert (μ • ℓ) _).dom = x.pool.lk.dom
    rw [FMap.dom_insert, Finset.insert_eq_of_mem hnl']
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real step again, and the move of the real environment
  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.acquire ℓ r)) (ρ.setThr s (κ PUnit.unit) pa) :=
    BStep.node hs NodeOf.acquire (TAct.acquire (T := T₀) ℓ cl r hh hj hlT hj₁ hj')
  have hMv0 : Move sem σr ga (.node (.acquire ℓ r))
      (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) ga' :=
    Move.node (EAct.node hpl (TAct.acquire ℓ cl' r hh' hjR hlR hj₁R hjrR)) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ (supp r) (.node (.acquire ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) pa, ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hℓs₀, hRs₀, hes₀⟩ := Tbl.supports_lk (Cfg.supports_tbl hs₀σ) hlR
  have hrs₀ : Supports (↑s₀ : Set 𝔸) r := fun π hπ => by
    have h := hes₀ π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hsr : supp r ⊆ s₀ := supp_subset hrs₀
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.acquire ℓ r) : MvLbl 𝔸 W Fml Y).given = supp r := rfl
  rw [hgiv, Finset.union_empty, Finset.union_eq_left.2 hsr] at hρ's
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkIns (Cfg.supports_tbl hs₀σ) hℓs₀
      (fun π hπ => by
        show (π • cl'.fml, π • LockE.held) = (cl'.fml, LockE.held)
        rw [((supp_supports (𝔸 := 𝔸) cl'.fml).mono (Finset.coe_subset.2 hRs₀)) π hπ]; rfl))
  have hgas : Supports (↑s₀ : Set 𝔸) ga' := Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) pa, ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp r ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ supp (μ • r) ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
  -- the clauses of the relation after that depend on the kind
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • pa)
      = θ • (κ PUnit.unit, pa) := by
    have h : θ • ((κ PUnit.unit, pa) : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml) =
        bd • (μ • (κ PUnit.unit, pa)) := by rw [smul_smul, hbdμ]
    rw [h]
    rfl
  have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) pa) := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, hat.rest.rest⟩
    show θ • (ρ.pool.insert s (κ PUnit.unit, pa)) =
      bd • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • pa))
    rw [FMap.smul_insert, FMap.smul_insert, hpl', hbdμs, he2]
  have hbdn' : bd (μ • ℓ) = μ • ℓ := hμℓ ▸ hbdn
  have htbl : BackTbl bd ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) pa).withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hbdn' hx'lk (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun m hm => ?_) (fun m _ => ?_) ?_ ?_
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkIns]
      exact FMap.val_insert_of_ne _ (fun e => hm (e.trans hμℓ.symm)) _
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val m = (θ • σr.toTbl).th.val m
      rw [Tbl.smul_lkIns]
      rfl
    · have h1 : (bd • x'.pool).lk.val (μ • ℓ) = some (bd • ((μ • cl).fml, LockE.held)) := by
        show (bd • (x.pool.lk.insert (μ • ℓ) ((μ • cl).fml, LockE.held))).val (μ • ℓ) = _
        rw [FMap.smul_val_fixed hbdn', FMap.val_insert_self]; rfl
      show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val (μ • ℓ) = _
      rw [h1, Tbl.smul_lkIns]
      dsimp only
      rw [ite_eq_left (Or.inl hnp'), hμℓ]
      show ((θ • σr.toTbl).lk.insert n (θ • (cl'.fml, LockE.held))).val n = _
      rw [FMap.val_insert_self]
      congr 1
      show (θ • cl'.fml, θ • LockE.held) = (bd • μ • cl.fml, bd • LockE.held)
      rw [smul_smul, hbdμ, hfml]
      rfl
    · have h := hat.tbl.th (μ • ℓ)
      show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val (μ • ℓ) = _
      rw [Tbl.smul_lkIns]
      exact h
  have hdirty : ∀ (ℓ₀ : 𝔸) (R : Fml) (p₀' : Part 𝔸 W Fml), x'.pool.lk.val ℓ₀ = some (R, .free p₀') →
      ℓ₀ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ₀ p₀') : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p₀'.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p₀') (tkn x'.park) := by
    intro ℓ₀ R p₀' hl₀ hnp₀
    have hne : ℓ₀ ≠ μ • ℓ := fun e => hnp₀ (e ▸ hnp')
    rw [hx'lk ℓ₀ hne] at hl₀
    rcases hat.dirty ℓ₀ R p₀' hl₀ hnp₀ with h | ⟨ℓ', R', p', h1, h2, h3⟩ | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ℓ', R', p', h1, h2, ?_⟩)
      rw [hx'lk ℓ' (fun e => h2 (e ▸ hnp'))]
      exact h3
    · exact Or.inr (Or.inr h)
  -- the tokens of the lazy side: those of the product before
  have hnT : μ • ℓ ∈ tkn x.prod := by
    have hsub : Sub (μ • p) x.prod := by
      have h : Sub (x.pool.part gL (.thr (μ s))) x.prod := sub_of_slot hI.prodOk hts
      rwa [Cfg.part_thr_of htx] at h
    obtain ⟨c, hc, -, -⟩ := cell_of_join_cell hjl
    exact tkn_mono hsub (Finset.mem_union_left _ (Finset.mem_union_right _
      (FMap.mem_dom_of_eq_some hc)))
  have htk' : Disjoint (tkn g₁') x.env.free :=
    Finset.disjoint_of_subset_left (fta_tkn_of_strip hstrip hnT) hat.tkFree
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  have hsupp : supp (μ • r) ⊆ x.seen := by
    have hTs := Tbl.supports_lk (Cfg.supports_tbl hI.seenPool) hxlk
    obtain ⟨-, -, hfs⟩ := hTs
    refine supp_subset fun π hπ => ?_
    have h := hfs π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  obtain ⟨hmove, hat'⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂')
    (T₁ := x.pool.toTbl) (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s)
    (B' := ∅) (N' := supp (μ • r)) H hat hfit hrm hMv0 hF hB hFl OwnKind.plain hstl hna
    (join_emp _) (join_emp _) hprod
    (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) hx'eq
    hsh hacc' (by rw [Finset.union_empty]; exact hsupp) (Finset.disjoint_empty_left _) hpool
    (hkp hpool) (ho' (hkp hpool)) ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl
    hat.restTbl hdirty
    (fun a ha => hat.thPriv (show a ∈ x.pool.th.dom from ha)) hbj htk'
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat'⟩

end

end SSA.Vf590ad4c.SC.Pool
