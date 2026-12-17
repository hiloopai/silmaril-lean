module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepStop.lean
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

theorem proof_fwdStep_stop (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .stop) := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK hck hsafe hout
  obtain ⟨v, κ₀, rfl⟩ := hK
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hR : RoundPool τz (θ • σr) σl := hat.round
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hlt := hR.pool (θ t)
  rw [Cfg.pool_smul_node θ ht, Option.map_some, Tree.bind_node] at hlt
  have hlt' : σl.pool.val (θ t) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun u => Tree.bind (θ • κ₀ (θ⁻¹ • u)) fun z => Tree.ret (τz z)), θ • p) := hlt
  have hpool : θ t ∈ σl.pool.dom := FMap.mem_dom_of_eq_some hlt'
  have hnp : θ t ∉ x.priv := fun h => Finset.disjoint_left.1 (fwd_priv_pool hat) h hpool
  have hs0 := hs
  cases hs0 with
  | base ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | fork ht' =>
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
  | release ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | destroy ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | @stop κ p₁ Q ht' htok hth hpQ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    clear ht'
    have htokl : σl.tok.val (θ t) = some (θ • Q) := by
      rw [hR.tok]; exact FMap.smul_val_of_some θ htok
    have hthθ : (θ • σr).th.val (θ t) = some (θ • (Q, ThrE.running)) :=
      FMap.smul_val_of_some θ hth
    have hsel := fwd_selTh' hat hck hnp (by rw [hthθ]; simp) (by
      show (θ • σr.toTbl.thIns t (Q, .stopped p)).th.val (θ t) ≠ _
      rw [thIns_smul_self, hthθ]; simp)
    have hthl : σl.th.val (θ t) = (θ • σr).th.val (θ t) := (backTbl_th_read hat.tbl hsel).symm
    have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ t) ∅ ∅
        (((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr (θ t)).dropTok
          (θ t)) :=
      Step.stop hlt' htokl (hthl.trans hthθ) (H.back.semEq θ Q p hpQ)
    have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
        (Dl ∪ ∅ ∪ supp zl.1, ((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr
          (θ t)).dropTok (θ t), Sum.inl x) :=
      EStep.mk hFl hstl (Finset.disjoint_empty_left _)
    -- the two tables after the step
    have hra : (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).toTbl =
        (θ • σr).toTbl.thIns (θ t) (θ • (Q, ThrE.stopped p)) :=
      Tbl.smul_thIns θ σr.toTbl t _
    have hla : (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).lk =
        (θ • σr).lk := by rw [congrArg Tbl.lk hra]; rfl
    have hta : ∀ m, m ≠ θ t →
        (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).th.val m =
        (θ • σr).th.val m := fun m hm => by
      rw [show (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).th =
        ((θ • σr).toTbl.thIns (θ t) (θ • (Q, ThrE.stopped p))).th from congrArg Tbl.th hra]
      exact FMap.val_insert_of_ne _ hm _
    have htb : ∀ m, m ≠ θ t → (((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr
        (θ t)).dropTok (θ t)).th.val m = σl.th.val m := fun m hm =>
      FMap.val_insert_of_ne _ hm _
    have hn' : (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).th.val
        (θ t) = (((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr
        (θ t)).dropTok (θ t)).th.val (θ t) := by
      show (θ • σr.toTbl.thIns t (Q, .stopped p)).th.val (θ t) = _
      rw [thIns_smul_self]
      exact (FMap.val_insert_self _ _ _).symm
    have htbl' := backTbl_th hat.tbl (θ t) hsel
      (σ' := ((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr (θ t)).dropTok
        (θ t))
      (τ' := (θ • q.1).withTbl
        (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)).toTbl)
      rfl hla htb hta hn'
    have hheap := heapRel_tbl ∅ {θ t} (σa := θ • σr) (σb := σl)
      (σb' := ((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr (θ t)).dropTok
        (θ t))
      (fun m _ => congrFun (congrArg FMap.val hla) m) (fun m _ => rfl)
      (fun m hm => hta m (by simpa using hm)) (fun m hm => htb m (by simpa using hm))
      (fun m hm => absurd hm (Finset.notMem_empty m)) (fun m hm => absurd hm (Finset.notMem_empty m))
      (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hn')
      (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hthl.symm)
      hat.heap
    have hround : RoundPool τz
        (θ • (((σr.withTbl (σr.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t))
        (((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr (θ t)).dropTok
          (θ t)) := by
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, Cfg.smul_withTbl]
      refine ⟨fun b => ?_, fun b => hR.out b, ?_, hR.rest⟩
      · show (σl.pool.erase (θ t)).val b = (((θ • σr).pool.erase (θ t)).val b).map _
        by_cases hb : b = θ t
        · subst hb; simp
        · rw [FMap.val_erase_of_ne _ hb, FMap.val_erase_of_ne _ hb]
          exact hR.pool b
      · show σl.tok.erase (θ t) = (θ • σr).tok.erase (θ t)
        rw [hR.tok]
    have hrest := BackPool.of_th_dom hat.rest
      (σ' := ((σl.withTbl (σl.toTbl.thIns (θ t) (θ • Q, .stopped (θ • p)))).dropThr (θ t)).dropTok
        (θ t))
      (fun b _ => by
        by_cases hb : b = θ t
        · subst hb
          rw [FMap.mem_dom_iff, FMap.mem_dom_iff, ← hn', hthl]
          show (∃ e, (θ • σr.toTbl.thIns t (Q, .stopped p)).th.val (θ t) = some e) ↔ _
          rw [thIns_smul_self, hthθ]
          simp
        · rw [FMap.mem_dom_iff, FMap.mem_dom_iff, htb b hb])
    exact ⟨θ, _, _, hstL, rfl, fun _ _ _ => rfl,
      fwdAt_step H hat hF hs hd hFl hstl (Finset.disjoint_empty_left _) hsafe hout
        (fun a ha => absurd ha (Finset.notMem_empty a)) hround hrest htbl' hheap⟩
  | @stopRest κ p₁ r' Q ht' htok hpQ hth hj =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    clear ht'
    have htokl : σl.tok.val (θ t) = some (θ • Q) := by
      rw [hR.tok]; exact FMap.smul_val_of_some θ htok
    have hthθ : (θ • σr).th.val (θ t) = none := by
      rw [show (θ • σr).th = θ • σr.th from rfl, FMap.smul_val_apply, hth]; rfl
    have hthl : σl.th.val (θ t) = none := fwd_th_none hat hpool hthθ
    have hjθ : Join (θ • p) σl.rest (θ • r') := by
      rw [hR.rest]; exact NomSepAlg.join_smul θ hj
    have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ t) ∅ ∅
        (((σl.dropThr (θ t)).setRest (θ • r')).dropTok (θ t)) :=
      Step.stopRest hlt' htokl (H.back.semEq θ Q p hpQ) hthl hjθ
    have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
        (Dl ∪ ∅ ∪ supp zl.1, ((σl.dropThr (θ t)).setRest (θ • r')).dropTok (θ t), Sum.inl x) :=
      EStep.mk hFl hstl (Finset.disjoint_empty_left _)
    have hround : RoundPool τz (θ • (((σr.dropThr t).setRest r').dropTok t))
        (((σl.dropThr (θ t)).setRest (θ • r')).dropTok (θ t)) := by
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr]
      refine ⟨fun b => ?_, fun b => hR.out b, ?_, rfl⟩
      · show (σl.pool.erase (θ t)).val b = (((θ • σr).pool.erase (θ t)).val b).map _
        by_cases hb : b = θ t
        · subst hb; simp
        · rw [FMap.val_erase_of_ne _ hb, FMap.val_erase_of_ne _ hb]
          exact hR.pool b
      · show σl.tok.erase (θ t) = (θ • σr).tok.erase (θ t)
        rw [hR.tok]
    exact ⟨θ, _, _, hstL, rfl, fun _ _ _ => rfl,
      fwdAt_step H hat hF hs hd hFl hstl (Finset.disjoint_empty_left _) hsafe hout
        (fun a ha => absurd ha (Finset.notMem_empty a)) hround (BackPool.of_th hat.rest rfl)
        ⟨hat.tbl.lk, hat.tbl.th⟩ (fwd_heap_congr (σa := θ • σr) (σb := σl) rfl rfl hat.heap)⟩

end

end SSA.V15c66f83.SC.Pool
