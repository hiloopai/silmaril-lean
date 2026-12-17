module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepRel.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdStep_rel (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .release) := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK _hck hsafe hout
  obtain ⟨v, κ₀, rfl⟩ := hK
  have hs0 := hs
  cases hs0 with
  | base ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | fork ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | stop ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | stopRest ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | ret ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => Tree.ret_ne_node _ _ _ h.symm)
  | join ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | detach ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | newlock ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | acquire ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | destroy ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | @release ℓ κ p₁ r p' T' ht' hT =>
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
  have hv : v = ℓ := by cases Tree.node_act_inj h1; rfl
  subst v
  obtain rfl := Tree.node_inj h1
  clear h1 ht'
  have hTθ := TAct.smul H.back.semEq θ hT
  change TAct sem (θ • σr.toTbl) (θ • p) (Lbl.release (θ ℓ) (θ • r)) (θ • T') (θ • p') at hTθ
  cases hT with
  | release _ cl _ hh hj hl hpR hj₀ hj' =>
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hR : RoundPool τz (θ • σr) σl := hat.round
  obtain ⟨zl, hFl⟩ := hat.fitL
  -- the thread in the lazy pool
  have hlt := hR.pool (θ t)
  rw [Cfg.pool_smul_node θ ht, Option.map_some, Tree.bind_node] at hlt
  -- the lock, held in the two tables
  have hlkθ : (θ • σr).lk.val (θ ℓ) = some (θ • cl.fml, .held) := by
    have := FMap.smul_val_of_some θ hl
    exact this
  have hjθ := NomSepAlg.join_smul θ hj
  rw [smul_cell] at hjθ
  obtain ⟨cc, hcc, hccf, hcch⟩ := cell_of_join_cell hjθ
  obtain ⟨e, hle, heh⟩ := lk_of_part_cell hFl hlt hcc
  have heh' : e = .held := by
    cases e with
    | held => rfl
    | free _ => simp [LockE.isHeld, hcch hh] at heh
  subst heh'
  have hlkl : σl.lk.val (θ ℓ) = (θ • σr).lk.val (θ ℓ) := by
    rw [hle, hlkθ, hccf, LCell.smul_fml]
  have hpriv : θ ℓ ∉ x.priv := fun hm =>
    Finset.disjoint_left.1 (fwd_priv_apart hat) hm
      (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hle))
  -- the lazy step
  obtain ⟨T₂', hTl, hT₂lk, hT₂th⟩ := TAct.retable (T₂ := σl.toTbl) hTθ (fun _ => hlkl)
    (fun h => by simp [Lbl.isLk] at h)
  have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ t) ∅ ∅
      ((σl.withTbl T₂').setThr (θ t)
        (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')) :=
    Step.release hlt hTl
  have htbl := TAct.tbl_eq hTθ
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ ∅ ∪ supp zl.1, (σl.withTbl T₂').setThr (θ t)
        (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p'), Sum.inl x) :=
    EStep.mk hFl hstl (Finset.disjoint_empty_left _)
  -- the two tables after the step
  have hla : ∀ m, m ≠ θ ℓ → (θ • ((σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t
      (κ₀ PUnit.unit) p')).lk.val m = (θ • σr).lk.val m :=
    fun m hm => htbl.1 m (fun h => hm h.1)
  have hlb : ∀ m, m ≠ θ ℓ → ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).lk.val m =
      σl.lk.val m := fun m hm => by
    show T₂'.lk.val m = _
    rw [hT₂lk m, ite_eq_right (fun h => hm h.1)]
  have hm' : (θ • ((σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t
      (κ₀ PUnit.unit) p')).lk.val (θ ℓ) = ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).lk.val (θ ℓ) := by
    show _ = T₂'.lk.val (θ ℓ)
    rw [hT₂lk, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  have hta : (θ • ((σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t
      (κ₀ PUnit.unit) p')).th = (θ • σr).th :=
    FMap.ext_val (funext fun m => htbl.2 m (fun h => by simp [Lbl.isLk] at h))
  have htb : ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).th = σl.th :=
    FMap.ext_val (funext fun m => by
      show T₂'.th.val m = _
      rw [hT₂th m, ite_eq_right (fun h => by simp [Lbl.isLk] at h)])
  have hsel := backTbl_sel_lk hat.tbl hpriv (τ := (θ • q.1).withTbl (θ • σr).toTbl) hlkθ
  have htbl' := backTbl_lk hat.tbl (θ ℓ) hsel
    (τ' := (θ • q.1).withTbl (θ • ((σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t
      (κ₀ PUnit.unit) p')).toTbl) hlb hla hm' htb hta
  have hheap := heapRel_tbl {θ ℓ} ∅ (σa := θ • σr) (σb := σl)
    (fun m hm => hla m (by simpa using hm)) (fun m hm => hlb m (by simpa using hm))
    (fun a _ => congrFun (congrArg FMap.val hta) a) (fun a _ => congrFun (congrArg FMap.val htb) a)
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hm')
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hlkl.symm)
    (fun a ha => absurd ha (Finset.notMem_empty a)) (fun a ha => absurd ha (Finset.notMem_empty a))
    hat.heap
  have hround : RoundPool τz (θ • ((σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t
      (κ₀ PUnit.unit) p')) ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')) := by
    refine ⟨fun a => ?_, fun a => hR.out a, hR.tok, hR.rest⟩
    rw [Cfg.smul_setThr, Cfg.smul_withTbl]
    show ((σl.pool.insert (θ t) _).val a) = (((θ • σr).pool.insert (θ t) _).val a).map _
    by_cases ha : a = θ t
    · subst ha
      rw [FMap.val_insert_self, FMap.val_insert_self]
      rfl
    · rw [FMap.val_insert_of_ne _ ha, FMap.val_insert_of_ne _ ha]
      exact hR.pool a
  exact ⟨θ, _, _, hstL, rfl, fun _ _ _ => rfl,
    fwdAt_step H hat hF hs hd hFl hstl (Finset.disjoint_empty_left _) hsafe hout
      (fun a ha => absurd ha (Finset.notMem_empty a)) hround (BackPool.of_th hat.rest htb) htbl'
      hheap⟩

end

end SSA.V15c66f83.SC.Pool
