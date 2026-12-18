module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrRelB.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRelB.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)
open _root_.SSA.V13afee2b.SC.Pool (FtrDirty ftrN ftrPart ftr_prod_rel ftr_shown_eq)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftr_own_ok (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrCaseOk M sem E fz own G Rs F τz d Jr fun θ pre x ℓ r =>
      ftrN θ pre ℓ ∈ x.priv ∨ (ftrN θ pre ℓ ∉ x.priv ∧ x.pool.lk.val (ftrN θ pre ℓ) = none ∧
        FtrDirty x (ftrN θ pre ℓ) (ftrPart θ pre r)) := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB hJ ho hkp ho'
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hact =>
  cases hn
  cases hact with
  | release _ cl _ hh hj hlk0 hpR hj0 hj1 =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT =>
  cases hT with
  | release _ cl' _ hh' hjg hlk' hpR' hjg0 hjg1 =>
  rename_i s p p' T₀ κ p₀ p₁ g₀ g₁
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set n : 𝔸 := ftrN θ pre ℓ with hn
  have hμℓ : μ ℓ = n := by rw [hμ, FinPerm.mul_apply]; rfl
  have hpl0 : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl0, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.release, n⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool, ← hμℓ]; exact Cfg.pool_smul_node μ hs
  -- the cell of the lock in the part of the lazy thread
  have hjμ : Join (μ • p₀) (cell W n (μ • cl)) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell, hμℓ] at this
  have hj0μ : Join (μ • r) (μ • p₁) (μ • p₀) := NomSepAlg.join_smul μ hj0
  have hj1μ : Join (μ • p₁) (cell W n ((μ • cl).setHeld false)) (μ • p') := by
    have := NomSepAlg.join_smul μ hj1
    rwa [smul_cell, hμℓ] at this
  have hhμ : (μ • cl).held = true := hh
  obtain ⟨Rx, -, hpx⟩ := Cfg.take_thr hprodx htx
  have hnx : n ∈ tkn x.prod := by
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hjμ) (Sub.of_join_left hpx))
    simp [tkn, FMap.mem_dom_of_eq_some hcz]
  have hnw : n ∉ x.wait := fun h => Finset.disjoint_left.1 hI.tkWait hnx h
  have hns : n ∈ x.seen := tkn_subset_of_supports hI.seenProd hnx
  have hbdn : bd n = n := bdPerm_apply_of
    (fun b hb e => hnw (e ▸ hat.proph.wait b hb))
    (fun b hb e => hat.proph.seen b hb (e ▸ hns))
  have hθℓ : θ ℓ = n := by
    have : bd n = θ ℓ := FinPerm.apply_inv_self bd (θ ℓ)
    rw [← this, hbdn]
  -- the formula of the cell is that of the real table
  have hfml : cl.fml = cl'.fml := by
    obtain ⟨Rg, -, hpg⟩ := Cfg.take_thr hat.prodR hs
    obtain ⟨Rz, -, hgz⟩ := Cfg.take_env hfit.prod
    have hsub : Sub (cell W ℓ cl) z :=
      Sub.trans (Sub.of_join_right hj) (Sub.trans (Sub.of_join_left hpg) (Sub.of_join_left hgz))
    have hzc : z.2.2.1.val ℓ = some (LCell.full true cl'.fml) := by
      rw [hfit.agree.cells ℓ, hlk']; rfl
    exact (cell_sub_full hsub hzc).1
  -- the table that the lazy step is done in: the own table, or the own table with the copy held
  set Rl : Fml := (μ • cl).fml with hRl
  have hsuppμ : supp (𝔸 := 𝔸) (μ • p) = supp (𝔸 := 𝔸) (μ • p₀) ∪ insert n (supp (𝔸 := 𝔸) Rl) := by
    rw [part_W1 hW _ _ _ hjμ, supp_cell]
  obtain ⟨L₁, hT₁lk, hT₁ne, hkind, hsupT, hprod1, hold, hins⟩ :
      ∃ L₁ : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml)), L₁.val n = some (Rl, .held) ∧
        (∀ m, m ≠ n → L₁.val m = x.pool.lk.val m) ∧
        OwnKind x.pool x.priv (μ s) ⟨L₁, x.pool.th⟩ emp ∧
        (∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
          Supports (↑s₀ : Set 𝔸) (⟨L₁, x.pool.th⟩ : Tbl 𝔸 W Fml)) ∧
        BigJoin ((x.pool.withTbl ⟨L₁, x.pool.th⟩).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
          (x.pool.withTbl ⟨L₁, x.pool.th⟩).slots x.prod ∧
        (n ∈ x.priv ∨ ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) ∧
        (∀ e', L₁.insert n e' = x.pool.lk.insert n e') := by
    rcases hC with hp | ⟨hp, hnone, -⟩
    · -- an entry that the rest made: the real table reads the own table there
      have htb := hat.tbl.lk n
      have hL : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • (cl'.fml, LockE.held)) := by
        show (θ • σr.lk).val n = _
        rw [← hθℓ]; exact FMap.smul_val_of_some θ hlk'
      rw [hL, show (bd • x.pool).lk.val n = (x.pool.lk.val n).map (fun e => bd • e) from
        FMap.smul_val_fixed hbdn x.pool.lk] at htb
      cases hxn : x.pool.lk.val n with
      | none =>
        exfalso
        rw [hxn] at htb
        simp only [Option.map_none] at htb
        split_ifs at htb with hc
        first
          | (cases htb)
          | exact Finset.disjoint_left.1 hI.privApart hp
              (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some htb.symm))
      | some e₀ =>
        obtain ⟨R₀, e₁⟩ := e₀
        rw [hxn] at htb
        simp only [Option.map_some, Or.inl hp, ite_true] at htb
        obtain ⟨hR₀, he₁⟩ := Prod.mk.inj (Option.some.inj htb)
        have he₁' : e₁ = .held := by
          cases e₁ with
          | held => rfl
          | free _ => cases he₁
        subst he₁'
        have hR₀' : R₀ = Rl := by
          have h1 := congrArg (fun f : Fml => bd⁻¹ • f) hR₀
          simp only [inv_smul_smul] at h1
          rw [← h1, hRl, LCell.smul_fml, hfml, hμ, mul_smul]
        subst hR₀'
        exact ⟨x.pool.lk, hxn, fun m _ => rfl, OwnKind.plain,
          fun s₀ h => Cfg.supports_tbl h, hprodx, Or.inl hp, fun e' => rfl⟩
    · -- no entry: a private copy is put held first
      refine ⟨x.pool.lk.insert n (Rl, .held), FMap.val_insert_self _ _ _,
        fun m hm => FMap.val_insert_of_ne _ hm _, OwnKind.deferRel hnone hp htx, ?_, ?_,
        Or.inr (fun e he => by rw [hnone] at he; cases he), fun e' => FMap.insert_insert _ _ _ _⟩
      · intro s₀ h
        obtain ⟨-, -, hpS⟩ := Cfg.supports_thr h htx
        rw [hsuppμ] at hpS
        have hns₀ : n ∈ s₀ := hpS (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have hRs₀ : supp (𝔸 := 𝔸) Rl ⊆ s₀ := fun a ha =>
          hpS (Finset.mem_union_right _ (Finset.mem_insert_of_mem ha))
        have hRS : Supports (↑s₀ : Set 𝔸) Rl :=
          (supp_supports Rl).mono (Finset.coe_subset.2 hRs₀)
        exact Tbl.supports_lkIns (T := x.pool.toTbl) (Cfg.supports_tbl h) hns₀
          (fun π hπ => Prod.ext (hRS π hπ) rfl)
      · show BigJoin ((x.pool.withTbl (x.pool.toTbl.lkIns n (Rl, .held))).part _)
          (x.pool.withTbl (x.pool.toTbl.lkIns n (Rl, .held))).slots x.prod
        rw [Cfg.part_lkIns, Cfg.slots_lkIns]
        refine BigJoin.put (fun h => ?_) hprodx (join_comm (join_emp _))
        rw [Cfg.lock_mem_slots, FMap.mem_dom_iff] at h
        obtain ⟨e, he⟩ := h
        rw [hnone] at he
        cases he
  set T₁ : Tbl 𝔸 W Fml := ⟨L₁, x.pool.th⟩ with hT₁
  -- the lazy step in the own table
  have hTl : TAct sem T₁ (μ • p) (.release n (μ • r)) (T₁.lkIns n (Rl, .free (μ • r))) (μ • p') :=
    TAct.release n (μ • cl) (μ • r) hhμ hjμ hT₁lk (hsem μ _ _ hpR) hj0μ hj1μ
  have hstl : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (μ s) ∅ ∅
      (((x.pool.withTbl T₁).withTbl (T₁.lkIns n (Rl, .free (μ • r)))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p')) :=
    Step.release (σ := x.pool.withTbl T₁) htx hTl
  obtain ⟨cz, hcz, hczh, hprod⟩ := ftr_prod_rel (σ := x.pool.withTbl T₁)
    (c' := (fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) hprod1 htx hT₁lk hjμ hhμ hj0μ hj1μ Rl
  set σ₂' : Cfg 𝔸 S W Fml Y := ((x.pool.withTbl T₁).withTbl (T₁.lkIns n (Rl, .free (μ • r)))).setThr
    (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p') with hσ₂'
  set zb : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2) with hzb
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, zb, x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅, x.park⟩ with hx'
  have hpriv' : x'.priv = x.priv := Finset.union_empty _
  have hxlk' : x'.pool.lk = L₁.insert n (Rl, .free (μ • r)) := rfl
  have hsh : (LzSt.shown x') = (LzSt.shown x) :=
    ftr_shown_eq (x := x) (x' := x') (hins _) rfl hpriv' hcz hczh rfl hold
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p'' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p'') := fun k v κ' p'' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  -- the real step again, and the move of the real environment
  have hbs : BStep M sem ρ s ∅ ∅ (.node (.release ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.release (TAct.release ℓ cl r hh hj hlk0 hpR hj0 hj1)
  have hMv0 : Move sem σr ga (.node (.release ℓ r))
      (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) ga' :=
    Move.node (EAct.node hpl (TAct.release ℓ cl' r hh' hjg hlk' hpR' hjg0 hjg1)) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ ∅ (.node (.release ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) :=
    hMv0.supports hs₀σ (by have h := MvLbl.supports_iff.1 hl₀s; exact h)
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
  -- the clauses of the relation after that depend on the kind
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, fun b hb h => hat.proph.seen b hb (Finset.union_empty x.seen ▸ h),
      hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y),
      μ • p') = θ • (κ PUnit.unit, p') := by
    show (bd • (μ • κ PUnit.unit), bd • (μ • p')) = (θ • κ PUnit.unit, θ • p')
    rw [smul_smul, smul_smul, hbdμ]
  have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, ?_⟩
    · show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
        bd • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • p'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl0, hbdμs, he2]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun a => ((x.pool.th.val a).map fun e => e.2.part).getD emp)
        (x.pool.th.dom.filter fun a => a ∉ x.priv ∪ ∅ ∧ a ∉ σl.th.dom) ph
      rw [Finset.union_empty]
      exact hph
  -- the real table after: the entry at the lock, renamed, is the new entry of the own table
  have hR : (bd • x'.pool).lk.val n = some (θ • (cl'.fml, LockE.free r)) := by
    show (bd • x'.pool.lk).val n = _
    rw [FMap.smul_val_fixed hbdn x'.pool.lk, hxlk', FMap.val_insert_self, Option.map_some]
    congr 1
    refine Prod.ext ?_ ?_
    · show bd • (μ • cl.fml) = θ • cl'.fml
      rw [smul_smul, hbdμ, hfml]
    · show LockE.free (bd • (μ • r)) = LockE.free (θ • r)
      rw [smul_smul, hbdμ]
  have htbl : BackTbl bd ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hbdn
      (fun m hm => by rw [hxlk', FMap.val_insert_of_ne _ hm]; exact hT₁ne m hm)
      (fun m _ => rfl) (fun m _ => by rw [hpriv']) (fun m _ => Iff.rfl) (fun m _ => Iff.rfl)
      (fun m hm => by
        show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).lk.val m = (θ • σr.toTbl).lk.val m
        rw [Tbl.smul_lkIns, hθℓ]
        exact FMap.val_insert_of_ne _ hm _)
      (fun m _ => rfl) ?_ ?_
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).lk.val n = _
      rw [Tbl.smul_lkIns, hθℓ, hR]
      show ((θ • σr.toTbl).lk.insert n (θ • (cl'.fml, LockE.free r))).val n = _
      rw [FMap.val_insert_self]
      exact (ite_eq_left (Or.inr rfl)).symm
    · rw [hpriv']
      exact hat.tbl.th n
  -- the private copies: the new entry, if it is no entry that the rest made, is dirty
  have hxn' : x'.pool.lk.val n = some (Rl, .free (μ • r)) := by
    rw [hxlk', FMap.val_insert_self]
  have hfree_ne : ∀ ℓ' (R' : Fml) (p'' : Part 𝔸 W Fml), x.pool.lk.val ℓ' = some (R', .free p'') →
      ℓ' ∉ x.priv → ℓ' ≠ n := fun ℓ' R' p'' h hp e => by
    subst e
    rcases hold with h' | h'
    · exact hp h'
    · cases h' _ h
  have hxval : ∀ ℓ', ℓ' ≠ n → x'.pool.lk.val ℓ' = x.pool.lk.val ℓ' := fun ℓ' h => by
    rw [hxlk', FMap.val_insert_of_ne _ h]; exact hT₁ne ℓ' h
  have hdirty : ∀ (ℓ₀ : 𝔸) (R₀ : Fml) (q₀ : Part 𝔸 W Fml), x'.pool.lk.val ℓ₀ = some (R₀, .free q₀) →
      ℓ₀ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ₀ q₀) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p'' : Part 𝔸 W Fml), ℓ' ∈ q₀.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p'')) ∨
      ¬ Disjoint (tkn q₀) (tkn x'.park) := by
    intro ℓ₀ R₀ q₀ hl hnp
    rw [hpriv'] at hnp ⊢
    by_cases h0 : ℓ₀ = n
    · rw [h0, hxn'] at hl
      obtain ⟨-, hq⟩ := Prod.mk.inj (Option.some.inj hl)
      have hq₀ : q₀ = μ • r := by cases hq; rfl
      rw [h0, hq₀]
      rw [h0] at hnp
      rcases hC with hp | ⟨-, -, hd⟩
      · exact absurd hp hnp
      rcases hd with d1 | ⟨ℓ', hℓ', hℓ'p, hℓ'c⟩ | d3
      · exact Or.inl d1
      · refine Or.inr (Or.inl ?_)
        by_cases e : ℓ' = n
        · exact ⟨ℓ', Rl, μ • r, hℓ', hℓ'p, by rw [e]; exact hxn'⟩
        · rcases hℓ'c with e' | ⟨R', p'', h⟩
          · exact absurd e' e
          · exact ⟨ℓ', R', p'', hℓ', hℓ'p, by rw [hxval ℓ' e]; exact h⟩
      · exact Or.inr (Or.inr d3)
    · rw [hxval ℓ₀ h0] at hl
      rcases hat.dirty ℓ₀ R₀ q₀ hl hnp with h | ⟨ℓ', R', p'', h1, h2, h3⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨ℓ', R', p'', h1, h2,
          by rw [hxval ℓ' (hfree_ne ℓ' R' p'' h3 h2)]; exact h3⟩)
      · exact Or.inr (Or.inr h)
  have hdirtyTh : ∀ (a : 𝔸) (Q₁ : Fml) (q₁ : Part 𝔸 W Fml),
      x'.pool.th.val a = some (Q₁, .stopped q₁) → a ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop a q₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) := by
    intro a Q₁ q₁ ha hnp
    rw [hpriv'] at hnp
    exact hat.dirtyTh a Q₁ q₁ ha hnp
  -- the tokens of the lazy side: the same names
  have htkn : tkn zb = tkn x.prod := by
    simp only [tkn, zb, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hcz)]
  have htk' : Disjoint (tkn zb) x.env.free := by rw [htkn]; exact hat.tkFree
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := T₁) (k₀ := emp)
    (k' := x.park) (r' := σ₂'.rest) (g₁' := zb) (s₁ := μ s) (B' := ∅) (N' := ∅)
    H hat hfit hrm hMv0 hF hB hFl hkind hstl hna (join_emp _) (join_emp _) hprod
    (fun s₀ h => ⟨hsupT s₀ h, by rw [supp_emp]; exact Finset.empty_subset _⟩) rfl
    hsh hacc' (Finset.empty_subset _) (Finset.disjoint_empty_left _) hpool (hkp hpool)
    (ho' (hkp hpool)) ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl hdirty
    hdirtyTh hbj htk'
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩

end

end SSA.V3d458426.SC.Pool
