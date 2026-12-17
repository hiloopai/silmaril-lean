module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepJoin.lean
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

theorem proof_fwdStep_join (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .join) := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK hck hsafe hout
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
  | detach ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | release ht' =>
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
  | @join a κ p₁ pq p' T' ht' hT =>
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
  have hv : v = a := by cases Tree.node_act_inj h1; rfl
  subst v
  obtain rfl := Tree.node_inj h1
  clear h1 ht'
  have hTθ := TAct.smul H.back.semEq θ hT
  change TAct sem (θ • σr.toTbl) (θ • p) (Lbl.join (θ a) (θ • pq)) (θ • T') (θ • p') at hTθ
  cases hT with
  | join _ Q _ hj ha hj' =>
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hR : RoundPool τz (θ • σr) σl := hat.round
  obtain ⟨zl, hFl⟩ := hat.fitL
  -- the thread in the lazy pool
  have hlt := hR.pool (θ t)
  rw [Cfg.pool_smul_node θ ht, Option.map_some, Tree.bind_node] at hlt
  -- the thread joined, in the two tables
  have hthθ : (θ • σr).th.val (θ a) = some (θ • (Q, ThrE.stopped pq)) := FMap.smul_val_of_some θ ha
  have hjθ := NomSepAlg.join_smul θ hj
  rw [smul_hdl] at hjθ
  have hn : θ a ∈ σl.th.dom := th_of_part_hdl hFl hlt hjθ
  have hnone : (θ • σr.toTbl.thDel a).th.val (θ a) = none := TAct.th_ent_none hTθ rfl rfl trivial
  have htbl := TAct.tbl_eq hTθ
  have hsel := fwd_selTh hat hck hn (by rw [hthθ]; simp)
    (by
      show (θ • σr.toTbl.thDel a).th.val (θ a) ≠ _
      rw [hnone, hthθ]; simp)
  have hthl : σl.th.val (θ a) = (θ • σr).th.val (θ a) := by
    have := hat.tbl.th (θ a)
    rw [ite_eq_right hsel.1, ite_eq_right hsel.2] at this
    exact this.symm
  -- the lazy step
  obtain ⟨T₂', hTl, hT₂lk, hT₂th⟩ := TAct.retable (T₂ := σl.toTbl) hTθ
    (fun h => by simp [Lbl.isLk] at h) (fun _ => Or.inl hthl)
  have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ t) ∅ (supp (θ • pq))
      ((σl.withTbl T₂').setThr (θ t)
        (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')) :=
    Step.join hlt hTl
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ supp (θ • pq) ∪ supp zl.1, (σl.withTbl T₂').setThr (θ t)
        (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p'), Sum.inl x) :=
    EStep.mk hFl hstl (Finset.disjoint_empty_left _)
  -- the two tables after the step
  have hla : (θ • ((σr.withTbl (σr.toTbl.thDel a)).setThr t (κ₀ PUnit.unit) p')).lk =
      (θ • σr).lk :=
    FMap.ext_val (funext fun m => htbl.1 m (fun h => by simp [Lbl.isLk] at h))
  have hlb : ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).lk = σl.lk :=
    FMap.ext_val (funext fun m => by
      show T₂'.lk.val m = _
      rw [hT₂lk m, ite_eq_right (fun h => by simp [Lbl.isLk] at h)])
  have hta : ∀ m, m ≠ θ a → (θ • ((σr.withTbl (σr.toTbl.thDel a)).setThr t
      (κ₀ PUnit.unit) p')).th.val m = (θ • σr).th.val m :=
    fun m hm => htbl.2 m (fun h => hm h.1)
  have htb : ∀ m, m ≠ θ a → ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).th.val m =
      σl.th.val m := fun m hm => by
    show T₂'.th.val m = _
    rw [hT₂th m, ite_eq_right (fun h => hm h.1)]
  have hn' : (θ • ((σr.withTbl (σr.toTbl.thDel a)).setThr t
      (κ₀ PUnit.unit) p')).th.val (θ a) = ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')).th.val (θ a) := by
    show _ = T₂'.th.val (θ a)
    rw [hT₂th, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  have htbl' := backTbl_th hat.tbl (θ a) hsel
    (τ' := (θ • q.1).withTbl (θ • ((σr.withTbl (σr.toTbl.thDel a)).setThr t
      (κ₀ PUnit.unit) p')).toTbl) hlb hla htb hta hn'
  have hheap := heapRel_tbl ∅ {θ a} (σa := θ • σr) (σb := σl)
    (fun m _ => congrFun (congrArg FMap.val hla) m) (fun m _ => congrFun (congrArg FMap.val hlb) m)
    (fun m hm => hta m (by simpa using hm)) (fun m hm => htb m (by simpa using hm))
    (fun m hm => absurd hm (Finset.notMem_empty m)) (fun m hm => absurd hm (Finset.notMem_empty m))
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hn')
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hthl.symm)
    hat.heap
  have hround : RoundPool τz (θ • ((σr.withTbl (σr.toTbl.thDel a)).setThr t
      (κ₀ PUnit.unit) p')) ((σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p')) := by
    refine ⟨fun b => ?_, fun b => hR.out b, hR.tok, hR.rest⟩
    rw [Cfg.smul_setThr, Cfg.smul_withTbl]
    show ((σl.pool.insert (θ t) _).val b) = (((θ • σr).pool.insert (θ t) _).val b).map _
    by_cases hb : b = θ t
    · subst hb
      rw [FMap.val_insert_self, FMap.val_insert_self]
      rfl
    · rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb]
      exact hR.pool b
  have hown : θ a ∉ x.pool.th.dom := fwd_notMem_own_th hat hsel
  have hrest := BackPool.of_th_dom hat.rest (σ' := (σl.withTbl T₂').setThr (θ t)
      (Tree.bind (θ • κ₀ (θ⁻¹ • PUnit.unit)) fun z => Tree.ret (τz z)) (θ • p'))
    (fun b hb => by
      have hb' : b ≠ θ a := fun e => hown (e ▸ hb)
      rw [FMap.mem_dom_iff, FMap.mem_dom_iff, htb b hb'])
  exact ⟨θ, _, _, hstL, rfl, fun _ _ _ => rfl,
    fwdAt_step H hat hF hs hd hFl hstl (Finset.disjoint_empty_left _) hsafe hout
      (fun a ha => Finset.mem_union_left _ (Finset.mem_union_right _
        (Nom.mem_supp_smul.2 (by rwa [FinPerm.inv_apply_self]))))
      hround hrest htbl' hheap⟩

end

end SSA.V15c66f83.SC.Pool
