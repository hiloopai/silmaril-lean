module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepNew.lean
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

theorem proof_fwdAt_reperm {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hag : ∀ a ∈ D, θ' a = θ a) :
    FwdAt M sem E own G Rs F τz d θ' pre gh x (D, σr, q) l := by
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hag' : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hag a (hsD ha)
  have eσ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hag'
  have e1 : θ' • q.1 = θ • q.1 :=
    Supports.smul_eq_of_eqOn (fun π hπ => congrArg Prod.fst (hsq π hπ)) hag'
  have e21 : θ' • q.2.1 = θ • q.2.1 :=
    Supports.smul_eq_of_eqOn (fun π hπ => congrArg (fun y => y.2.1) (hsq π hπ)) hag'
  have e22 : θ' • q.2.2 = θ • q.2.2 :=
    Supports.smul_eq_of_eqOn (fun π hπ => congrArg (fun y => y.2.2) (hsq π hπ)) hag'
  have hround : RoundPool τz (θ • σr) l.2.1 := hat.round
  have hrest : BackPool (bdPerm pre) l.2.1 x (θ • q.1) := hat.rest
  have htbl : BackTbl (bdPerm pre) ∅ l.2.1 x ((θ • q.1).withTbl (θ • σr).toTbl) := hat.tbl
  have hheap : HeapRel (θ • σr) (θ • q.2.1) l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := hat.heap
  have henv : x.env = θ • q.2.2 := hat.env
  exact
    { hat with
      fixG := fun a ha => (hag a (hat.gKnown ha)).trans (hat.fixG a ha)
      names := ⟨s, hsD, hsσ, hsq, fun a ha => by rw [hag a (hsD ha)]; exact hsθ a ha⟩
      env := by rw [show θ' • (D, σr, q).2.2.2.2 = θ' • q.2.2 from rfl, e22]; exact henv
      round := by rw [show θ' • (D, σr, q).2.1 = θ' • σr from rfl, eσ]; exact hround
      rest := by rw [show θ' • (D, σr, q).2.2.1 = θ' • q.1 from rfl, e1]; exact hrest
      tbl := by
        rw [show θ' • (D, σr, q).2.2.1 = θ' • q.1 from rfl,
          show θ' • (D, σr, q).2.1 = θ' • σr from rfl, e1, eσ]
        exact htbl
      heap := by
        show HeapRel (θ' • σr) (θ' • q.2.1) l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)
        rw [eσ, e21]; exact hheap }

theorem proof_fwdStep_newlock (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .newlock) := by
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
  | join ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | detach ht' =>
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
  | @newlock R κ p₁ r p' ℓ T' ht' hT =>
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
  have hv : v = R := by cases Tree.node_act_inj h1; rfl
  subst v
  obtain rfl := Tree.node_inj h1
  clear h1 ht'
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  -- a name fresh on the lazy side
  have hℓD : ℓ ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self ℓ)
    (Finset.mem_union_left _ h)
  obtain ⟨ℓ', hℓ'⟩ := Infinite.exists_notMem_finset (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ D.image θ ∪
    (pre.map Prod.fst).toFinset ∪ (pre.map Prod.snd).toFinset)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hℓ'
  obtain ⟨⟨⟨⟨hℓ'Dl, hℓ'z⟩, hℓ'D⟩, hℓ'f⟩, hℓ's⟩ := hℓ'
  set θ' : FinPerm 𝔸 := FinPerm.swap (θ ℓ) ℓ' * θ with hθ'
  have hθ'ℓ : θ' ℓ = ℓ' := by simp [hθ']
  have hag : ∀ a ∈ D, θ' a = θ a := fun a ha => by
    rw [hθ', FinPerm.mul_apply]
    refine FinPerm.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => hℓ'D a ha e)
    exact hℓD ((θ.toPerm.injective e) ▸ ha)
  have hat' := proof_fwdAt_reperm hat hag
  have hR : RoundPool τz (θ' • σr) σl := hat'.round
  -- the thread in the lazy pool
  have hlt := hR.pool (θ' t)
  rw [Cfg.pool_smul_node θ' ht, Option.map_some, Tree.bind_node] at hlt
  -- the lock, in neither table
  have hTθ := TAct.smul H.back.semEq θ' hT
  change TAct sem (θ' • σr.toTbl) (θ' • p) (Lbl.newlock (θ' ℓ) (θ' • R) (θ' • r)) (θ' • T')
    (θ' • p') at hTθ
  rw [hθ'ℓ] at hTθ
  cases hT with
  | newlock _ _ _ hP hl hpR hj hj' =>
  have hlkθ : (θ' • σr).lk.val ℓ' = none := by
    rw [← hθ'ℓ, show (θ' • σr).lk = θ' • σr.lk from rfl, FMap.smul_val_apply, hl]; rfl
  have hlD : σl.lk.dom ⊆ Dl :=
    FMap.dom_subset_of_supports fun π hπ => congrArg Tbl.lk (Cfg.supports_tbl hat.knownL.pool π hπ)
  have hlkl : σl.lk.val ℓ' = none := by
    cases h : σl.lk.val ℓ' with
    | none => rfl
    | some e => exact absurd (hlD (FMap.mem_dom_of_eq_some h)) hℓ'Dl
  -- the lazy step
  obtain ⟨T₂', hTl, hT₂lk, hT₂th⟩ := TAct.retable (T₂ := σl.toTbl) hTθ
    (fun _ => hlkl.trans hlkθ.symm) (fun h => by simp [Lbl.isLk] at h)
  have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ' t) {ℓ'} {ℓ'}
      ((σl.withTbl T₂').setThr (θ' t)
        (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p')) :=
    Step.newlock hlt hTl
  have htbl := TAct.tbl_eq hTθ
  have hdl : Disjoint ({ℓ'} : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    Finset.disjoint_singleton_left.2 (by simp [hℓ'Dl, hℓ'z])
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ {ℓ'} ∪ supp zl.1, (σl.withTbl T₂').setThr (θ' t)
        (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p'), Sum.inl x) :=
    EStep.mk hFl hstl hdl
  -- the two tables after the step
  have hla : ∀ m, m ≠ ℓ' → (θ' • ((σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).setThr t
      (κ₀ ℓ) p')).lk.val m = (θ' • σr).lk.val m :=
    fun m hm => htbl.1 m (fun h => hm h.1)
  have hlb : ∀ m, m ≠ ℓ' → ((σl.withTbl T₂').setThr (θ' t)
      (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p')).lk.val m =
      σl.lk.val m := fun m hm => by
    show T₂'.lk.val m = _
    rw [hT₂lk m, ite_eq_right (fun h => hm h.1)]
  have hm' : (θ' • ((σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).setThr t
      (κ₀ ℓ) p')).lk.val ℓ' = ((σl.withTbl T₂').setThr (θ' t)
      (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p')).lk.val ℓ' := by
    show _ = T₂'.lk.val ℓ'
    rw [hT₂lk, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  have hta : (θ' • ((σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).setThr t
      (κ₀ ℓ) p')).th = (θ' • σr).th :=
    FMap.ext_val (funext fun m => htbl.2 m (fun h => by simp [Lbl.isLk] at h))
  have htb : ((σl.withTbl T₂').setThr (θ' t)
      (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p')).th = σl.th :=
    FMap.ext_val (funext fun m => by
      show T₂'.th.val m = _
      rw [hT₂th m, ite_eq_right (fun h => by simp [Lbl.isLk] at h)])
  -- the real table reads the lazy table at the new lock: the own table has it not, nor is it parked
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  obtain ⟨hxp, -, -, -, -, -, -, hxk⟩ := LzSt.supports_iff.1 hxs
  have hρ : bdPerm pre ℓ' = ℓ' := bdPerm_apply_of
    (fun b hb e => hℓ'f (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
    (fun b hb e => hℓ's (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)))
  have hown : (bdPerm pre • x.pool).lk.val ℓ' = none := by
    have hxl : x.pool.lk.val ℓ' = none := by
      cases h : x.pool.lk.val ℓ' with
      | none => rfl
      | some e =>
        exact absurd (FMap.dom_subset_of_supports
          (fun π hπ => congrArg Tbl.lk (Cfg.supports_tbl hxp π hπ)) (FMap.mem_dom_of_eq_some h))
          hℓ'Dl
    have := FMap.smul_val_apply (bdPerm pre) x.pool.lk ℓ'
    rw [hρ, hxl] at this
    exact this
  have hpk : ℓ' ∉ x.park.2.2.1.dom := fun h => hℓ'Dl (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun y : Part 𝔸 W Fml => y.2.2.1) (hxk π hπ)) h)
  have hsel : SelLk (bdPerm pre) ∅ x ℓ' :=
    ⟨fun e he => (by rw [hown] at he; cases he), fun _ hc => (by simp [hpk] at hc)⟩
  have htbl' := backTbl_lk hat'.tbl ℓ' hsel
    (τ' := (θ' • q.1).withTbl (θ' • ((σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).setThr t
      (κ₀ ℓ) p')).toTbl) hlb hla hm' htb hta
  have hheap := heapRel_tbl {ℓ'} ∅ (σa := θ' • σr) (σb := σl)
    (fun m hm => hla m (by simpa using hm)) (fun m hm => hlb m (by simpa using hm))
    (fun a _ => congrFun (congrArg FMap.val hta) a) (fun a _ => congrFun (congrArg FMap.val htb) a)
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hm')
    (fun m hm => by rw [Finset.mem_singleton.1 hm, hlkθ, hlkl])
    (fun a ha => absurd ha (Finset.notMem_empty a)) (fun a ha => absurd ha (Finset.notMem_empty a))
    hat'.heap
  have hround : RoundPool τz (θ' • ((σr.withTbl (σr.toTbl.lkIns ℓ (R, .free r))).setThr t
      (κ₀ ℓ) p')) ((σl.withTbl T₂').setThr (θ' t)
      (Tree.bind (θ' • κ₀ (θ'⁻¹ • ℓ')) fun z => Tree.ret (τz z)) (θ' • p')) := by
    refine ⟨fun a => ?_, fun a => hR.out a, hR.tok, hR.rest⟩
    rw [Cfg.smul_setThr, Cfg.smul_withTbl]
    show ((σl.pool.insert (θ' t) _).val a) = (((θ' • σr).pool.insert (θ' t) _).val a).map _
    by_cases ha : a = θ' t
    · subst ha
      rw [FMap.val_insert_self, FMap.val_insert_self]
      have hinv : θ'⁻¹ ℓ' = ℓ := by rw [← hθ'ℓ, FinPerm.inv_apply_self]
      simp only [Option.map_some]
      have hinv' : (θ'⁻¹ • ℓ' : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩) = ℓ := hinv
      rw [hinv']
    · rw [FMap.val_insert_of_ne _ ha, FMap.val_insert_of_ne _ ha]
      exact hR.pool a
  exact ⟨θ', _, _, hstL, rfl, fun a ha _ => hag a ha,
    fwdAt_step H hat' hF hs hd hFl hstl hdl hsafe hout
      (fun a ha => by
        rw [Finset.mem_singleton.1 ha, hθ'ℓ]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      hround (BackPool.of_th hat'.rest htb) htbl' hheap⟩

end

end SSA.V15c66f83.SC.Pool
