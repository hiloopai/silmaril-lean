module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepNew.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepFork.lean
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

theorem proof_fwdStep_fork (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .fork) := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK hck hsafe hout
  obtain ⟨v, κ₀, rfl⟩ := hK
  have hs0 := hs
  cases hs0 with
  | base ht' =>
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
  | release ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | destroy ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | @fork P Q κ p₁ pc pp pp' z₀ a T' ht' hP hpc hj hapool haout hT hz hatok =>
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
  have hv : v = (P, Q) := by cases Tree.node_act_inj h1; rfl
  subst v
  obtain rfl := Tree.node_inj h1
  clear h1 ht'
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  -- a name fresh on the lazy side
  have haD : a ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
    (Finset.mem_union_left _ h)
  obtain ⟨a', ha'⟩ := Infinite.exists_notMem_finset (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ supp (𝔸 := 𝔸) zl ∪
    D.image θ ∪ (pre.map Prod.fst).toFinset ∪ (pre.map Prod.snd).toFinset)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at ha'
  obtain ⟨⟨⟨⟨⟨ha'Dl, ha'z⟩, ha'zz⟩, ha'D⟩, ha'f⟩, ha's⟩ := ha'
  set θ' : FinPerm 𝔸 := FinPerm.swap (θ a) a' * θ with hθ'
  have hθ'a : θ' a = a' := by simp [hθ']
  have hag : ∀ b ∈ D, θ' b = θ b := fun b hb => by
    rw [hθ', FinPerm.mul_apply]
    refine FinPerm.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ha'D b hb e)
    exact haD ((θ.toPerm.injective e) ▸ hb)
  have hat' := fwdAt_reperm hat hag
  have hR : RoundPool τz (θ' • σr) σl := hat'.round
  -- the thread in the lazy pool
  have hlt := hR.pool (θ' t)
  rw [Cfg.pool_smul_node θ' ht, Option.map_some, Tree.bind_node] at hlt
  -- the new thread, in neither table
  have hTθ := TAct.smul H.back.semEq θ' hT
  change TAct sem (θ' • σr.toTbl) (θ' • pp) (Lbl.fork (θ' a) (θ' • Q)) (θ' • T') (θ' • pp')
    at hTθ
  rw [hθ'a] at hTθ
  cases hT with
  | fork _ _ hn hjh =>
  have hthθ : (θ' • σr).th.val a' = none := by
    rw [← hθ'a, show (θ' • σr).th = θ' • σr.th from rfl, FMap.smul_val_apply, hn]; rfl
  have hsl : Supports (↑Dl : Set 𝔸) σl := hat.knownL.pool
  have hthD : σl.th.dom ⊆ Dl :=
    FMap.dom_subset_of_supports fun π hπ => congrArg Tbl.th (Cfg.supports_tbl hsl π hπ)
  have hthl : σl.th.val a' = none := by
    cases h : σl.th.val a' with
    | none => rfl
    | some e => exact absurd (hthD (FMap.mem_dom_of_eq_some h)) ha'Dl
  have hids := Cfg.ids_subset hsl
  have hapl : a' ∉ σl.pool.dom := fun h => ha'Dl (hids (Finset.mem_union_left _ h))
  have haol : a' ∉ σl.out.dom := fun h => ha'Dl (hids (Finset.mem_union_right _ h))
  have hzl : a' ∉ zl.2.2.2.dom := fun h =>
    ha'zz (tkn_subset_supp zl (Finset.mem_union_right _ h))
  -- the lazy step
  obtain ⟨T₂', hTl, hT₂lk, hT₂th⟩ := TAct.retable (T₂ := σl.toTbl) hTθ
    (fun h => by simp [Lbl.isLk] at h) (fun _ => Or.inl (hthl.trans hthθ.symm))
  have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ' t) {a'} {a'} ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)) :=
    Step.fork hlt (Precise.smul H.back.semEq θ' hP) (H.back.semEq θ' P pc hpc)
      (NomSepAlg.join_smul θ' hj) hapl haol hTl hFl.prod hzl
  have htbl := TAct.tbl_eq hTθ
  have hdl : Disjoint ({a'} : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    Finset.disjoint_singleton_left.2 (by simp [ha'Dl, ha'z])
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ {a'} ∪ supp zl.1, ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)), Sum.inl x) :=
    EStep.mk hFl hstl hdl
  -- the two tables after the step
  have hla : (θ' • ((((σr.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl (σr.toTbl.thIns a (Q, .running))).setThr t (κ₀ (Sum.inl a)) pp').setTok a Q)).lk = (θ' • σr).lk :=
    FMap.ext_val (funext fun m => htbl.1 m (fun h => by simp [Lbl.isLk] at h))
  have hlb : ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)).lk = σl.lk :=
    FMap.ext_val (funext fun m => by
      show T₂'.lk.val m = _
      rw [hT₂lk m, ite_eq_right (fun h => by simp [Lbl.isLk] at h)])
  have hta : ∀ m, m ≠ a' → (θ' • ((((σr.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl (σr.toTbl.thIns a (Q, .running))).setThr t (κ₀ (Sum.inl a)) pp').setTok a Q)).th.val m = (θ' • σr).th.val m :=
    fun m hm => htbl.2 m (fun h => hm h.1)
  have htb : ∀ m, m ≠ a' → ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)).th.val m = σl.th.val m := fun m hm => by
    show T₂'.th.val m = _
    rw [hT₂th m, ite_eq_right (fun h => hm h.1)]
  have hn' : (θ' • ((((σr.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl (σr.toTbl.thIns a (Q, .running))).setThr t (κ₀ (Sum.inl a)) pp').setTok a Q)).th.val a' = ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)).th.val a' := by
    show _ = T₂'.th.val a'
    rw [hT₂th, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  -- the real table reads the lazy table at the new thread
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  obtain ⟨hxp, -, -, -, -, -, -, hxk⟩ := LzSt.supports_iff.1 hxs
  have hρ : bdPerm pre a' = a' := bdPerm_apply_of
    (fun b hb e => ha'f (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
    (fun b hb e => ha's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
  have hxD : x.pool.th.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (fun π hπ => congrArg Tbl.th (Cfg.supports_tbl hxp π hπ))
  have hown : a' ∉ (bdPerm pre • x.pool).th.dom := fun h => by
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 h
    have := FMap.smul_val_apply (bdPerm pre) x.pool.th a'
    rw [hρ] at this
    have hxl : x.pool.th.val a' = none := by
      cases h' : x.pool.th.val a' with
      | none => rfl
      | some e => exact absurd (hxD (FMap.mem_dom_of_eq_some h')) ha'Dl
    rw [hxl] at this
    have he' : (bdPerm pre • x.pool.th).val a' = some e := he
    rw [this] at he'
    cases he'
  have hpk : a' ∉ x.park.2.1.dom := fun h => ha'Dl (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun y : Part 𝔸 W Fml => y.2.1) (hxk π hπ)) h)
  have hsel : SelTh (bdPerm pre) ∅ x a' := ⟨hown, by simp [hpk]⟩
  have htbl' := backTbl_th hat'.tbl a' hsel
    (σ' := ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q))) (τ' := (θ' • q.1).withTbl (θ' • ((((σr.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl (σr.toTbl.thIns a (Q, .running))).setThr t (κ₀ (Sum.inl a)) pp').setTok a Q)).toTbl) hlb hla htb hta hn'
  have hheap := heapRel_tbl ∅ {a'} (σa := θ' • σr) (σb := σl) (σb' := ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)))
    (fun m _ => congrFun (congrArg FMap.val hla) m) (fun m _ => congrFun (congrArg FMap.val hlb) m)
    (fun m hm => hta m (by simpa using hm)) (fun m hm => htb m (by simpa using hm))
    (fun m hm => absurd hm (Finset.notMem_empty m)) (fun m hm => absurd hm (Finset.notMem_empty m))
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hn')
    (fun m hm => by rw [Finset.mem_singleton.1 hm, hthθ, hthl])
    hat'.heap
  have hround : RoundPool τz (θ' • ((((σr.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl (σr.toTbl.thIns a (Q, .running))).setThr t (κ₀ (Sum.inl a)) pp').setTok a Q)) ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)) := by
    rw [Cfg.smul_setTok, Cfg.smul_setThr, Cfg.smul_withTbl, Cfg.smul_setThr, hθ'a]
    refine ⟨fun b => ?_, fun b => hR.out b, ?_, hR.rest⟩
    · show (((σl.pool.insert a' _).insert (θ' t) _).val b) =
        ((((θ' • σr).pool.insert a' _).insert (θ' t) _).val b).map _
      by_cases hb : b = θ' t
      · subst hb
        rw [FMap.val_insert_self, FMap.val_insert_self]
        simp only [Option.map_some]
        have hinv : θ'⁻¹ a' = a := by rw [← hθ'a, FinPerm.inv_apply_self]
        congr 4
        exact congrArg κ₀ (congrArg Sum.inl hinv)
      · rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb]
        by_cases hb' : b = a'
        · subst hb'
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ hb', FMap.val_insert_of_ne _ hb']
          exact hR.pool b
    · show σl.tok.insert a' (θ' • Q) = (θ' • σr).tok.insert a' (θ' • Q)
      rw [hR.tok]
  have hrest := BackPool.of_th_dom hat'.rest (σ' := ((((σl.setThr a' (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inr PUnit.unit)) fun z => Tree.ret (τz z)) (θ' • pc)).withTbl T₂').setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • Sum.inl a')) fun z => Tree.ret (τz z)) (θ' • pp')).setTok a' (θ' • Q)))
    (fun b hb => by
      have hb' : b ≠ a' := fun e => ha'Dl (e ▸ hxD hb)
      rw [FMap.mem_dom_iff, FMap.mem_dom_iff, htb b hb'])
  exact ⟨θ', _, _, hstL, rfl, fun b hb _ => hag b hb,
    fwdAt_step H hat' hF hs hd hFl hstl hdl hsafe hout
      (fun b hb => by
        rw [Finset.mem_singleton.1 hb, hθ'a]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      hround hrest htbl' hheap⟩

end

end SSA.V15c66f83.SC.Pool
