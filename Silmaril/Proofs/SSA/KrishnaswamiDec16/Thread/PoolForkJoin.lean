module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForkJoin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Z : Type u}

theorem proof_bind_eq_node {x : Tree R Z} {k : Z → Tree R X} {α : Act} {κ' : R α → Tree R X}
    (hx : ∀ z, x ≠ ret z) (e : bind x k = node α κ') :
    ∃ κ : R α → Tree R Z, x = node α κ ∧ κ' = fun b => bind (κ b) k := by
  rcases Tree.cases x with rfl | ⟨z, rfl⟩ | ⟨α₁, κ, rfl⟩
  · rw [bot_bind] at e
    exact (bot_ne_node _ _ e).elim
  · exact (hx z rfl).elim
  · rw [bind_node] at e
    obtain rfl := node_act_inj e
    exact ⟨κ, rfl, (node_inj e).symm⟩

theorem proof_bind_ne_ret_of_ne {x : Tree R Z} {k : Z → Tree R X} (hx : ∀ z, x ≠ ret z) (v : X) :
    bind x k ≠ ret v := by
  rcases Tree.cases x with rfl | ⟨z, rfl⟩ | ⟨α₁, κ, rfl⟩
  · rw [bot_bind]
    exact bot_ne_ret v
  · exact (hx z rfl).elim
  · rw [bind_node]
    exact fun e => ret_ne_node _ _ _ e.symm

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_cont {Z : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (Tree.bind x k, p))
    (hx : ∀ z, x ≠ Tree.ret z) (hstop : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hch : ∀ P Q κ, x = Tree.node ⟨.inr .fork, (P, Q)⟩ κ →
      Tree.bind (κ (Sum.inr PUnit.unit)) k' = Tree.bind (κ (Sum.inr PUnit.unit)) k) :
    ∃ (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (p' : Part 𝔸 W Fml), x = Tree.node α κ ∧ σ'.pool.val t = some (Tree.bind (κ b) k, p') ∧
        Step M sem (σ.setThr t (Tree.bind x k') p) g t B N
          (σ'.setThr t (Tree.bind (κ b) k') p') := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have ht₂ : ∀ (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z),
      (σ.setThr t (Tree.bind (Tree.node α κ) k') p).pool.val t =
        some (Tree.node α (fun b => Tree.bind (κ b) k'), p) := fun α κ => by
    rw [Tree.bind_node]
    exact FMap.val_insert_self _ _ _
  have hpart : ∀ c : Tree (thrSigF 𝔸 Fml S).R X, (σ.setThr t c p).part g = σ.part g := fun c => by
    rw [Cfg.part_setThr]
    exact (congrArg (Function.update (σ.part g) (.thr t)) (Cfg.part_thr_of (g := g) ht).symm).trans
      (Function.update_eq_self _ _)
  have hslots : ∀ c : Tree (thrSigF 𝔸 Fml S).R X, (σ.setThr t c p).slots = σ.slots := fun c => by
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
  cases h with
  | @base kd v κ₀ p₁ e z B b w' h' ht' he hpe hact hj' =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, b, (h', p.2), rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.base (M := M) (sem := sem) (g := g) (ht₂ _ κ)
      (by rw [hpart, hslots]; exact he) hpe hact hj'
    rw [Cfg.setThr_setThr] at h₂ ⊢
    exact h₂
  | @fork P Q κ₀ p₁ pc pp pp' z a T' ht' hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, Sum.inl a, pp', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.fork (M := M) (sem := sem) (g := g) (ht₂ _ κ) hP hpc hsplit
      (show a ∉ (σ.pool.insert t _).dom by
        rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]; exact hap) hao hact
      (by rw [hpart, hslots]; exact hz) haz
    have e : ((((σ.setThr a (Tree.bind (κ (Sum.inr PUnit.unit)) k) pc).withTbl T').setThr t
        (Tree.bind (κ (Sum.inl a)) k) pp').setTok a Q).setThr t (Tree.bind (κ (Sum.inl a)) k') pp' =
        ((((σ.setThr t (Tree.bind (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) k') p).setThr a
          (Tree.bind (κ (Sum.inr PUnit.unit)) k') pc).withTbl T').setThr t
            (Tree.bind (κ (Sum.inl a)) k') pp').setTok a Q := by
      rw [hch P Q κ rfl]
      simp [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.insert_insert, FMap.insert_insert_mid]
    rw [e]
    exact h₂
  | stop ht' _ _ _ =>
    obtain ⟨κ, rfl, -⟩ := Tree.proof_bind_eq_node hx (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1
    exact (hstop κ rfl).elim
  | stopRest ht' _ _ _ _ =>
    obtain ⟨κ, rfl, -⟩ := Tree.proof_bind_eq_node hx (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1
    exact (hstop κ rfl).elim
  | ret ht' =>
    exact (Tree.proof_bind_ne_ret_of_ne hx _ (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1).elim
  | @join a κ₀ p₁ pq p' T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, PUnit.unit, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.join (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ PUnit.unit) k) p').setThr t
        (Tree.bind (κ PUnit.unit) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .join, a⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ PUnit.unit) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂
  | @detach a κ₀ p₁ p' T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, PUnit.unit, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.detach (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ PUnit.unit) k) p').setThr t
        (Tree.bind (κ PUnit.unit) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .detach, a⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ PUnit.unit) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂
  | @newlock Rf κ₀ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, ℓ, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.newlock (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ ℓ) k) p').setThr t (Tree.bind (κ ℓ) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .newlock, Rf⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ ℓ) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂
  | @acquire ℓ κ₀ p₁ r p' T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, PUnit.unit, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.acquire (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ PUnit.unit) k) p').setThr t
        (Tree.bind (κ PUnit.unit) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .acquire, ℓ⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ PUnit.unit) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂
  | @release ℓ κ₀ p₁ r p' T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, PUnit.unit, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.release (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ PUnit.unit) k) p').setThr t
        (Tree.bind (κ PUnit.unit) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .release, ℓ⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ PUnit.unit) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂
  | @destroy ℓ κ₀ p₁ r p' T' ht' hact =>
    obtain ⟨hc, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨κ, rfl, rfl⟩ := Tree.proof_bind_eq_node hx hc
    refine ⟨_, κ, PUnit.unit, p', rfl, FMap.val_insert_self _ _ _, ?_⟩
    have h₂ := Step.destroy (M := M) (sem := sem) (g := g) (ht₂ _ κ) hact
    have e : ((σ.withTbl T').setThr t (Tree.bind (κ PUnit.unit) k) p').setThr t
        (Tree.bind (κ PUnit.unit) k') p' =
        ((σ.setThr t (Tree.bind (Tree.node ⟨.inr .destroy, ℓ⟩ κ) k') p).withTbl T').setThr t
          (Tree.bind (κ PUnit.unit) k') p' := by
      simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
    rw [e]
    exact h₂

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Tbl.proof_thDel_of_none {T : Tbl 𝔸 W Fml} {a : 𝔸} (h : T.th.val a = none) : T.thDel a = T := by
  show (⟨T.lk, T.th.erase a⟩ : Tbl 𝔸 W Fml) = T
  have e : T.th.erase a = T.th := FMap.ext_val (funext fun b => by
    by_cases hb : b = a
    · subst hb
      rw [FMap.val_erase_self, h]
    · exact FMap.val_erase_of_ne _ hb)
  rw [e]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_fork {σ : Cfg 𝔸 S W Fml X} {g z ps px pp pp' : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, ps)) (hsplit : Join px pp ps) (hap : a ∉ σ.pool.dom)
    (hao : a ∉ σ.out.dom) (hth : σ.th.val a = none) (hpp' : Join pp (hdl W a Q) pp')
    (haz : a ∉ z.2.2.2.dom) (ca ct : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct
      pp').setTok a Q) g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ := by
  have hact : TAct sem σ.toTbl pp (.fork a Q) (σ.toTbl.thIns a (Q, .running)) pp' :=
    .fork a Q hth hpp'
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have has : Slot.thr a ∉ σ.slots := fun h => hap (Cfg.thr_mem_slots.1 h)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
  -- the child has its part, and the parent the other side
  let σ₁ : Cfg 𝔸 S W Fml X := (σ.setThr a ca px).setThr t ct pp
  have hts₁ : Slot.thr t ∈ (σ.setThr a ca px).slots := by
    rw [Cfg.slots_setThr]
    exact Finset.mem_insert_of_mem hts
  have hF₁ : FitsAt sem σ₁ g z := by
    refine ⟨?_, hF.agree, hF.good, ?_⟩
    · show BigJoin (((σ.setThr a _ px).setThr t _ pp).part g)
        ((σ.setThr a _ px).setThr t _ pp).slots z
      rw [Cfg.part_setThr, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts₁,
        Cfg.slots_setThr]
      exact BigJoin.add2 hts has hE hE' hpp
    · show Disjoint ((σ.pool.insert a _).insert t _).dom σ.out.dom
      rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
      exact Finset.disjoint_insert_left.2 ⟨hao, hF.out⟩
  have ht₁ : σ₁.pool.val t = some (ct, pp) := FMap.val_insert_self _ _ _
  have htm₁ : t ∈ σ₁.pool.dom := FMap.mem_dom_of_eq_some ht₁
  -- the parent gets the handle
  obtain ⟨z', hz', hA, hzr, hzw⟩ := TAct.fitsAt (σ := σ₁) hact hF₁ (i := .thr t)
    (Cfg.thr_mem_slots.2 htm₁) (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of ht₁)
  have e := Cfg.setThr_setThr ((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))) t
    ct ct pp pp'
  have htm' : Slot.thr t ∈ (σ₁.withTbl (σ.toTbl.thIns a (Q, .running))).slots :=
    Cfg.thr_mem_slots.2 htm₁
  have hz₁ : BigJoin (((σ₁.withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct pp').part g)
      ((σ₁.withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct pp').slots z' := by
    rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
    exact hz'
  -- the child gets the run token
  have haz' : a ∉ z'.2.2.2.dom := by rw [hzr]; exact haz
  have hat : Slot.tok a ∉
      ((σ₁.withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct pp').slots := fun hm => by
    have hm₀ := Cfg.tok_mem_slots.1 hm
    have hm' : a ∈ σ.tok.dom := hm₀
    obtain ⟨Q', hQ'⟩ := FMap.mem_dom_iff.1 hm'
    obtain ⟨r, -, hr⟩ := hF.prod.take (Cfg.tok_mem_slots.2 hm')
    rw [Cfg.part_tok_of hQ'] at hr
    exact haz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r, join_comm hr⟩))
  refine ⟨_, ⟨?_, hA, hact.good hF.good, ?_⟩, hzw, ?_⟩
  · rw [Cfg.part_setTok, Cfg.slots_setTok, ← e]
    exact BigJoin.put hat hz₁ (join_comm (join_runTok_of_not_mem Q haz'))
  · show Disjoint ((σ.pool.insert a _).insert t _).dom σ.out.dom
    rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
    exact Finset.disjoint_insert_left.2 ⟨hao, hF.out⟩
  · show z'.2.2.2.insert a ⟨Q⟩ = _
    rw [hzr]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_unfork {σ : Cfg 𝔸 S W Fml X} {g z' ps px pp pp' : Part 𝔸 W Fml} {t a : 𝔸}
    {c ca ct : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml}
    (hF : FitsAt sem ((((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct
      pp').setTok a Q) g z')
    (ht : σ.pool.val t = some (c, ps)) (hsplit : Join px pp ps) (hat : a ≠ t)
    (hap : σ.pool.val a = none) (hth : σ.th.val a = none) (htk : σ.tok.val a = none)
    (hpp' : Join pp (hdl W a Q) pp') :
    ∃ z, FitsAt sem σ g z ∧ z.1 = z'.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ ∧
      a ∉ z.2.2.2.dom := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have has : Slot.thr a ∉ σ.slots := fun h =>
    FMap.not_mem_dom_iff.2 hap (Cfg.thr_mem_slots.1 h)
  have hes : Slot.ent a ∉ σ.slots := fun h =>
    FMap.not_mem_dom_iff.2 hth (Cfg.ent_mem_slots.1 h)
  have hks : Slot.tok a ∉ σ.slots := fun h =>
    FMap.not_mem_dom_iff.2 htk (Cfg.tok_mem_slots.1 h)
  -- the pool without the run token
  let σ₃ : Cfg 𝔸 S W Fml X :=
    ((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct pp'
  have hsl : σ₃.slots = insert (.thr t) (insert (.ent a) (insert (.thr a) σ.slots)) := by
    show (((σ.setThr a ca px).withTbl ((σ.setThr a ca px).toTbl.thIns a (Q, .running))).setThr t
      ct pp').slots = _
    rw [Cfg.slots_setThr, Cfg.slots_thIns, Cfg.slots_setThr]
  have hpt : ∀ i, i ≠ .thr t → i ≠ .ent a → i ≠ .thr a → σ₃.part g i = σ.part g i := by
    intro i h1 h2 h3
    show (((σ.setThr a ca px).withTbl ((σ.setThr a ca px).toTbl.thIns a (Q, .running))).setThr t
      ct pp').part g i = _
    rw [Cfg.part_setThr, Function.update_of_ne h1, Cfg.part_thIns, Function.update_of_ne h2,
      Cfg.part_setThr, Function.update_of_ne h3]
  have hk₃ : Slot.tok a ∉ σ₃.slots := by
    rw [hsl]
    simp only [Finset.mem_insert, not_or]
    exact ⟨by simp, by simp, by simp, hks⟩
  have h0 := hF.prod
  rw [Cfg.part_setTok, Cfg.slots_setTok] at h0
  obtain ⟨r₁, hr₁, hjr⟩ := h0.take (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert hk₃] at hr₁
  rw [Function.update_self] at hjr
  have hr₁' : BigJoin (σ₃.part g) σ₃.slots r₁ := hr₁.congr fun i hi =>
    Function.update_of_ne (fun e : i = Slot.tok a => hk₃ (e ▸ hi)) _ _
  have er : r₁ = (z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.erase a) := join_runTok_eq hjr
  have hrun : z'.2.2.2.val a = some ⟨Q⟩ := runTok_sub ⟨r₁, join_comm hjr⟩
  -- the thread `t`, the entry of `a` and the thread `a`
  have ht₃ : σ₃.pool.val t = some (ct, pp') := FMap.val_insert_self _ _ _
  have ha₃ : σ₃.pool.val a = some (ca, px) :=
    (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _)
  have he₃ : σ₃.th.val a = some (Q, .running) := FMap.val_insert_self _ _ _
  have hts₃ : Slot.thr t ∈ σ₃.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₃)
  obtain ⟨E, hE, hpE⟩ := hr₁'.take hts₃
  rw [Cfg.part_thr_of ht₃] at hpE
  have hes₃ : Slot.ent a ∈ σ₃.slots.erase (.thr t) :=
    Finset.mem_erase.2 ⟨by simp, Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some he₃)⟩
  obtain ⟨e, he, hje⟩ := hE.take hes₃
  rw [Cfg.part_ent_of he₃] at hje
  obtain rfl : E = e := join_func hje (join_comm (join_emp e))
  have has₃ : Slot.thr a ∈ (σ₃.slots.erase (.thr t)).erase (.ent a) :=
    Finset.mem_erase.2 ⟨by simp, Finset.mem_erase.2 ⟨fun h => hat (Slot.thr.inj h),
      Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ha₃)⟩⟩
  obtain ⟨E₂, hE₂, hje₂⟩ := he.take has₃
  rw [Cfg.part_thr_of ha₃] at hje₂
  have hz : r₁.2.1.val a = some ⟨Q⟩ := by
    rw [er]
    show z'.2.1.val a = _
    rw [hF.agree.hdls]
    show ((σ.toTbl.thIns a (Q, .running)).th.val a).map _ = _
    rw [show (σ.toTbl.thIns a (Q, .running)).th.val a = some (Q, .running) from
      FMap.val_insert_self _ _ _]
    rfl
  obtain ⟨y, hy, hyh⟩ := join_xchg hpp' hpE
  obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hz)
  obtain ⟨hf, hhf, hy'⟩ := join_assoc' hy hje₂
  obtain rfl := join_func hhf (join_comm hsplit)
  have hset : ((σ₃.slots.erase (.thr t)).erase (.ent a)).erase (.thr a) =
      σ.slots.erase (.thr t) := by
    rw [hsl]
    ext i
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases h4 with h4 | h4 | h4 | h4
      · exact (h3 h4).elim
      · exact (h2 h4).elim
      · exact (h1 h4).elim
      · exact ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => has (e ▸ h2), fun e => hes (e ▸ h2), h1, Or.inr (Or.inr (Or.inr h2))⟩
  rw [hset] at hE₂
  have hE₂' : BigJoin (σ.part g) (σ.slots.erase (.thr t)) E₂ := hE₂.congr fun i hi =>
    hpt i (Finset.ne_of_mem_erase hi) (fun e => hes (e ▸ Finset.mem_of_mem_erase hi))
      (fun e => has (e ▸ Finset.mem_of_mem_erase hi))
  have hprod := BigJoin.of_take hts hE₂' (by rw [Cfg.part_thr_of ht]; exact hy')
  have hAg : (σ.toTbl.thIns a (Q, .running)).Agree z' := hF.agree
  have hGd : (σ.toTbl.thIns a (Q, .running)).Good sem := hF.good
  have hA := (hAg.thDel a).runDel (a := a) (fun Q' h => by
    rw [show ((σ.toTbl.thIns a (Q, .running)).thDel a).th.val a = none from
      FMap.val_erase_self _ _] at h
    cases h)
  have hT : (σ.toTbl.thIns a (Q, .running)).thDel a = σ.toTbl := by
    rw [Tbl.thDel_thIns_self, Tbl.proof_thDel_of_none hth]
  have hG : σ.toTbl.Good sem := by
    have h1 := hGd.thDel a
    rwa [hT] at h1
  refine ⟨_, ⟨hprod, ?_, hG, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := hA
    rw [hT] at h1
    rw [er]
    exact h1
  · refine Finset.disjoint_left.2 fun b hb hbo => ?_
    have hba : b ≠ a := fun e => FMap.not_mem_dom_iff.2 hap (e ▸ hb)
    refine Finset.disjoint_left.1 hF.out ?_ hbo
    show b ∈ ((σ.pool.insert a _).insert t _).dom
    rw [FMap.dom_insert, FMap.dom_insert]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
  · rw [er]
  · rw [er]
    show z'.2.2.2 = (z'.2.2.2.erase a).insert a ⟨Q⟩
    refine FMap.ext_val (funext fun b => ?_)
    by_cases hb : b = a
    · subst hb
      rw [FMap.val_insert_self, hrun]
    · rw [FMap.val_insert_of_ne _ hb, FMap.val_erase_of_ne _ hb]
  · rw [er]
    show a ∉ (z'.2.2.2.erase a).dom
    rw [FMap.dom_erase]
    exact Finset.notMem_erase _ _

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_unframe {σ : Cfg 𝔸 S W Fml X} {g f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hF : FitsAt sem (σ.setThr t c' pf) g z)
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) :
    ∃ gf, Join g f gf ∧ FitsAt sem σ gf z := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have h0 := hF.prod
  rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts] at h0
  obtain ⟨b, hb, hz⟩ := bigJoin_shift hts Cfg.env_mem_slots (by simp) h0
    (show Join p f (Function.update (σ.part g) (.thr t) pf (.thr t)) by
      rw [Function.update_self]; exact hpf)
  rw [Function.update_of_ne (by simp)] at hb
  have hb' : Join g f b := hb
  refine ⟨b, hb', hz.congr fun i _ => ?_, hF.agree, hF.good, hF.out.mono_left ?_⟩
  · by_cases h1 : i = .thr t
    · subst h1
      rw [Function.update_self, Cfg.part_thr_of ht]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = .env
      · subst h2
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, Cfg.part_env (σ := σ) (g := g) b,
          Function.update_of_ne h2]
  · show σ.pool.dom ⊆ (σ.pool.insert t _).dom
    rw [FMap.dom_insert]
    exact Finset.subset_insert _ _

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.proof_ext' {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool.val = τ.pool.val)
    (h3 : σ.tok.val = τ.tok.val) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ := by
  obtain ⟨T, pl, tk, o, r⟩ := σ
  obtain ⟨T', pl', tk', o', r'⟩ := τ
  obtain rfl : T = T' := h1
  obtain rfl : pl = pl' := FMap.ext_val h2
  obtain rfl : tk = tk' := FMap.ext_val h3
  obtain rfl : o = o' := h4
  obtain rfl : r = r' := h5
  rfl

namespace FJ

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_th_a (h : FJ a t Q σ τ) : τ.th.val a = some (Q, .running) := by
  show τ.toTbl.th.val a = _
  rw [h.tbl]
  exact FMap.val_insert_self _ _ _

theorem proof_withTbl_up (h : FJ a t Q σ τ) {T : Tbl 𝔸 W Fml} (hT : T.th.val a = none) :
    FJ a t Q (σ.withTbl T) (τ.withTbl (T.thIns a (Q, .running))) :=
  ⟨rfl, hT, h.no_a, h.thr, h.tok_a, h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

theorem proof_withTbl_down (h : FJ a t Q σ τ) {T : Tbl 𝔸 W Fml}
    (hT : T.th.val a = some (Q, .running)) : FJ a t Q (σ.withTbl (T.thDel a)) (τ.withTbl T) :=
  ⟨by
    show T = (T.thDel a).thIns a (Q, .running)
    rw [Tbl.thIns_thDel, Tbl.thIns_self hT], FMap.val_erase_self _ _, h.no_a, h.thr, h.tok_a,
    h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

theorem proof_setThr (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    FJ a t Q (σ.setThr s c p) (τ.setThr s c p) :=
  ⟨h.tbl, h.na, (FMap.val_insert_of_ne _ hsa.symm _).trans h.no_a, fun b hbt hba => by
    show (τ.pool.insert s (c, p)).val b = (σ.pool.insert s (c, p)).val b
    rw [FMap.val_insert, FMap.val_insert, h.thr b hbt hba], h.tok_a, h.no_tok, h.tok, h.out,
    h.no_out, h.rest⟩

theorem proof_setThr_left (h : FJ a t Q σ τ) (hat : a ≠ t) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : FJ a t Q (σ.setThr t c p) τ :=
  ⟨h.tbl, h.na, (FMap.val_insert_of_ne _ hat _).trans h.no_a, fun b hbt hba =>
    (h.thr b hbt hba).trans (FMap.val_insert_of_ne _ hbt _).symm, h.tok_a, h.no_tok, h.tok, h.out,
    h.no_out, h.rest⟩

theorem proof_setThr_right (h : FJ a t Q σ τ) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    FJ a t Q σ (τ.setThr a c p) :=
  ⟨h.tbl, h.na, h.no_a, fun b hbt hba => (FMap.val_insert_of_ne _ hba _).trans (h.thr b hbt hba),
    h.tok_a, h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

theorem proof_dropThr (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) :
    FJ a t Q (σ.dropThr s) (τ.dropThr s) :=
  ⟨h.tbl, h.na, (FMap.val_erase_of_ne _ hsa.symm).trans h.no_a, fun b hbt hba => by
    show (τ.pool.erase s).val b = (σ.pool.erase s).val b
    rw [FMap.val_erase, FMap.val_erase, h.thr b hbt hba], h.tok_a, h.no_tok, h.tok, h.out,
    h.no_out, h.rest⟩

theorem proof_putOut (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) (x : X) (p : Part 𝔸 W Fml) :
    FJ a t Q (σ.putOut s x p) (τ.putOut s x p) :=
  ⟨h.tbl, h.na, h.no_a, h.thr, h.tok_a, h.no_tok, h.tok, by
    show τ.out.insert s (x, p) = σ.out.insert s (x, p)
    rw [h.out], (FMap.val_insert_of_ne _ hsa.symm _).trans h.no_out, h.rest⟩

theorem proof_dropOut (h : FJ a t Q σ τ) (s : 𝔸) : FJ a t Q (σ.dropOut s) (τ.dropOut s) :=
  ⟨h.tbl, h.na, h.no_a, h.thr, h.tok_a, h.no_tok, h.tok, by
    show τ.out.erase s = σ.out.erase s
    rw [h.out], by
    show (σ.out.erase s).val a = none
    rw [FMap.val_erase]
    split_ifs
    · rfl
    · exact h.no_out, h.rest⟩

theorem proof_setTok (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) (Q' : Fml) :
    FJ a t Q (σ.setTok s Q') (τ.setTok s Q') :=
  ⟨h.tbl, h.na, h.no_a, h.thr, (FMap.val_insert_of_ne _ hsa.symm _).trans h.tok_a,
    (FMap.val_insert_of_ne _ hsa.symm _).trans h.no_tok, fun b hb => by
    show (τ.tok.insert s Q').val b = (σ.tok.insert s Q').val b
    rw [FMap.val_insert, FMap.val_insert, h.tok b hb], h.out, h.no_out, h.rest⟩

theorem proof_dropTok (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) : FJ a t Q (σ.dropTok s) (τ.dropTok s) :=
  ⟨h.tbl, h.na, h.no_a, h.thr, (FMap.val_erase_of_ne _ hsa.symm).trans h.tok_a,
    (FMap.val_erase_of_ne _ hsa.symm).trans h.no_tok, fun b hb => by
    show (τ.tok.erase s).val b = (σ.tok.erase s).val b
    rw [FMap.val_erase, FMap.val_erase, h.tok b hb], h.out, h.no_out, h.rest⟩

theorem proof_setRest (h : FJ a t Q σ τ) (r : Part 𝔸 W Fml) : FJ a t Q (σ.setRest r) (τ.setRest r) :=
  ⟨h.tbl, h.na, h.no_a, h.thr, h.tok_a, h.no_tok, h.tok, h.out, h.no_out, rfl⟩

end FJ

section Carries

variable {a t : 𝔸} {Q : Fml}
  {L : Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) → Prop}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fjl_carries_up :
    CarriesTh (FJL (S := S) (X := X) a t Q L) (fun s => s ≠ t ∧ s ≠ a) a (some (Q, .running)) where
  tbl T h hT := ⟨h.1.proof_withTbl_up (hT.trans h.1.na), h.2⟩
  setThr c p h hs := by
    refine ⟨h.1.proof_setThr hs.2 c p, ?_⟩
    show L ((Cfg.pool _).val t) ((Cfg.pool _).val t) ((Cfg.pool _).val a)
    simp only [Cfg.setThr]
    rw [FMap.val_insert_of_ne _ hs.1.symm, FMap.val_insert_of_ne _ hs.1.symm,
      FMap.val_insert_of_ne _ hs.2.symm]
    exact h.2
  dropThr h hs := by
    refine ⟨h.1.proof_dropThr hs.2, ?_⟩
    show L ((Cfg.pool _).val t) ((Cfg.pool _).val t) ((Cfg.pool _).val a)
    simp only [Cfg.dropThr]
    rw [FMap.val_erase_of_ne _ hs.1.symm, FMap.val_erase_of_ne _ hs.1.symm,
      FMap.val_erase_of_ne _ hs.2.symm]
    exact h.2
  putOut x p h hs := ⟨h.1.proof_putOut hs.2 x p, h.2⟩
  setTok Q' h hs := ⟨h.1.proof_setTok hs.2 Q', h.2⟩
  dropTok h hs := ⟨h.1.proof_dropTok hs.2, h.2⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fjl_carries_down :
    CarriesTh (fun τ σ => FJL (S := S) (X := X) a t Q L σ τ) (fun s => s ≠ t ∧ s ≠ a) a none where
  tbl T h hT := ⟨h.1.proof_withTbl_down (hT.trans h.1.proof_th_a), h.2⟩
  setThr c p h hs := by
    refine ⟨h.1.proof_setThr hs.2 c p, ?_⟩
    show L ((Cfg.pool _).val t) ((Cfg.pool _).val t) ((Cfg.pool _).val a)
    simp only [Cfg.setThr]
    rw [FMap.val_insert_of_ne _ hs.1.symm, FMap.val_insert_of_ne _ hs.1.symm,
      FMap.val_insert_of_ne _ hs.2.symm]
    exact h.2
  dropThr h hs := by
    refine ⟨h.1.proof_dropThr hs.2, ?_⟩
    show L ((Cfg.pool _).val t) ((Cfg.pool _).val t) ((Cfg.pool _).val a)
    simp only [Cfg.dropThr]
    rw [FMap.val_erase_of_ne _ hs.1.symm, FMap.val_erase_of_ne _ hs.1.symm,
      FMap.val_erase_of_ne _ hs.2.symm]
    exact h.2
  putOut x p h hs := ⟨h.1.proof_putOut hs.2 x p, h.2⟩
  setTok Q' h hs := ⟨h.1.proof_setTok hs.2 Q', h.2⟩
  dropTok h hs := ⟨h.1.proof_dropTok hs.2, h.2⟩

end Carries

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_toL (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    FJL a t Q (ThrL cs ct ca pp' px ps) σ τ :=
  ⟨h.fj, h.thr_s, h.thr_t, h.thr_a⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_ofL (h : FJL a t Q (ThrL cs ct ca pp' px ps) σ τ) (hsplit : Join px pp ps)
    (hd : Join pp (hdl W a Q) pp') (hne : a ≠ t) : FJThr a t Q cs ct ca pp pp' px ps σ τ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hsplit, hd, hne⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_eq (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    τ = (((σ.setThr a ca px).withTbl
      (σ.toTbl.thIns a (Q, .running))).setThr t ct pp').setTok a Q := by
  refine Cfg.proof_ext' h.fj.tbl (funext fun b => ?_) (funext fun b => ?_) h.fj.out h.fj.rest
  · show τ.pool.val b = ((σ.pool.insert a _).insert t _).val b
    rw [FMap.val_insert, FMap.val_insert]
    split_ifs with h1 h2
    · rw [h1]
      exact h.thr_t
    · rw [h2]
      exact h.thr_a
    · exact h.fj.thr b h1 h2
  · show τ.tok.val b = (σ.tok.insert a Q).val b
    rw [FMap.val_insert]
    split_ifs with h1
    · rw [h1]
      exact h.fj.tok_a
    · exact h.fj.tok b h1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_fits_down (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z' : Part 𝔸 W Fml}
    (hF : FitsAt sem τ g z') :
    ∃ z, FitsAt sem σ g z ∧ z.1 = z'.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ ∧
      a ∉ z.2.2.2.dom := by
  rw [h.proof_eq] at hF
  exact hF.proof_unfork h.thr_s h.split h.ne h.fj.no_a h.fj.na h.fj.no_tok h.hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_no_hdl (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z' : Part 𝔸 W Fml}
    (hF : FitsAt sem τ g z') {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : τ.pool.val s = some (c, p)) (hst : s ≠ t) : p.2.1.val a = none := by
  obtain ⟨y, hy⟩ := bigJoin_join (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
    (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some h.thr_t)) (fun e => hst (Slot.thr.inj e))
    hF.prod
  rw [Cfg.part_thr_of hs, Cfg.part_thr_of h.thr_t] at hy
  exact no_hdl_of_join hy h.hd

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_mem_pool {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : FJ a t Q σ τ)
    (ht : t ∈ σ.pool.dom) (ht' : t ∈ τ.pool.dom) {b : 𝔸} (hb : b ≠ a) :
    b ∈ τ.pool.dom ↔ b ∈ σ.pool.dom := by
  by_cases hbt : b = t
  · subst hbt
    exact ⟨fun _ => ht, fun _ => ht'⟩
  · rw [FMap.mem_dom_iff, FMap.mem_dom_iff, h.thr b hbt hb]

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FJThr.proof_step_child {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g a B N τ') (haB : a ∉ B) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.proof_fits_down hF
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = σ.setThr t (Tree.bind x k') px := ⟨_, rfl⟩
  have ht₀ : S₀.pool.val t = some (Tree.bind x k', px) := by
    rw [hS₀]
    exact FMap.val_insert_self _ _ _
  have hσ₀ : ∀ c p, S₀.setThr t c p = σ.setThr t c p := fun c p => by
    rw [hS₀, Cfg.setThr_setThr]
  have hσ₁ : S₀.setThr t (Tree.bind x k) ps = σ := by
    rw [hσ₀, Cfg.setThr_self h.thr_s]
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.proof_unframe (σ := S₀) (c' := Tree.bind x k)
    (by rw [hσ₁]; exact hFσ) ht₀ h.split
  have hA : FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u) S₀ τ := by
    rw [hS₀]
    exact ⟨h.fj.proof_setThr_left h.ne _ _, h.thr_t, h.thr_a.trans (FMap.val_insert_self _ _ _).symm⟩
  have hnrb : ∀ v, (Tree.bind x k') ≠ Tree.ret v := Tree.proof_bind_ne_ret_of_ne hnr
  have hnsb : ∀ κ, (Tree.bind x k') ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
    fun κ e => by
      obtain ⟨κ₁, e₁, -⟩ := Tree.proof_bind_eq_node hnr e
      exact hns κ₁ e₁
  obtain ⟨S₁, hstep₀, hA₁⟩ := Step.carry_ren
    (R := fun τ σ => FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u) σ τ)
    (g' := gf) (s' := t) proof_fjl_carries_down
    (fun c p hR => ⟨(hR.1.proof_setThr_left h.ne c p).proof_setThr_right c p,
      (FMap.val_insert_of_ne _ h.ne.symm _).trans hR.2.1,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm⟩)
    hs hA
    (by
      show S₀.toTbl = τ.toTbl.thDel a
      rw [h.fj.tbl, Tbl.thDel_thIns_self, hS₀]
      exact (Tbl.proof_thDel_of_none h.fj.na).symm)
    haB (fun c p hc => h.proof_no_hdl hF hc h.ne) (ht₀.trans h.thr_a.symm)
    (fun v p e => hnrb v (Prod.mk.inj (Option.some.inj (h.thr_a.symm.trans e))).1)
    (fun κ p e => hnsb κ (Prod.mk.inj (Option.some.inj (h.thr_a.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF.prod
      exact ⟨z, hF₀.prod, ez, fun b _ hb hb' => hb (by
        rw [er, FMap.dom_insert]
        exact Finset.mem_insert_of_mem hb')⟩)
    (fun b _ hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some h.thr_t)
      have hba : b ≠ a := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some h.thr_a)
      refine ⟨fun hm => ?_, ?_, hbt, hba⟩
      · rw [hS₀] at hm
        have hm' : b ∈ insert t σ.pool.dom := hm
        rcases Finset.mem_insert.1 hm' with e | hm'
        · exact hbt e
        · exact hbp ((h.fj.proof_mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
            (FMap.mem_dom_of_eq_some h.thr_t) hba).2 hm')
      · rw [hS₀]
        show b ∉ σ.out.dom
        rw [← h.fj.out]
        exact hbo)
  obtain ⟨c', p', pf', ht₁, hpf', hstep₁⟩ := hstep₀.frame_of_fits ⟨z, hF₀⟩ ht₀ h.split hgf
    hnrb hnsb
  obtain ⟨α, κ, b, p'', hxe, ht₂, hstep₂⟩ := hstep₁.proof_cont (k' := k)
    (FMap.val_insert_self _ _ _) hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ht₂))
  rw [Cfg.setThr_setThr, hσ₁, Cfg.setThr_setThr] at hstep₂
  refine ⟨_, α, κ, b, p', pf', z, hxe, hFσ, ez, hstep₂, hA₁.1.proof_setThr_left h.ne _ _, ?_, hA₁.2.1,
    ?_, hpf', h.hd, h.ne⟩
  · rw [← hp']
    exact FMap.val_insert_self _ _ _
  · rw [hA₁.2.2, ht₁, hc']

theorem FJThr.proof_step_body {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDRev sem Qa Spa Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' ∧
        M.SafeDRev sem Qa Spa (Da ∪ N) (Tree.bind (κ b) k') px' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.proof_fits_down hF
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = σ.setThr t (Tree.bind x k') px := ⟨_, rfl⟩
  have ht₀ : S₀.pool.val t = some (Tree.bind x k', px) := by
    rw [hS₀]
    exact FMap.val_insert_self _ _ _
  have hσ₀ : ∀ c p, S₀.setThr t c p = σ.setThr t c p := fun c p => by
    rw [hS₀, Cfg.setThr_setThr]
  have hσ₁ : S₀.setThr t (Tree.bind x k) ps = σ := by
    rw [hσ₀, Cfg.setThr_self h.thr_s]
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.proof_unframe (σ := S₀) (c' := Tree.bind x k)
    (by rw [hσ₁]; exact hFσ) ht₀ h.split
  have hA : FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u) S₀ τ := by
    rw [hS₀]
    exact ⟨h.fj.proof_setThr_left h.ne _ _, h.thr_t, h.thr_a.trans (FMap.val_insert_self _ _ _).symm⟩
  have hnrb : ∀ v, (Tree.bind x k') ≠ Tree.ret v := Tree.proof_bind_ne_ret_of_ne hnr
  have hnsb : ∀ κ, (Tree.bind x k') ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
    fun κ e => by
      obtain ⟨κ₁, e₁, -⟩ := Tree.proof_bind_eq_node hnr e
      exact hns κ₁ e₁
  -- the step, with `stop` after the body
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₁⟩ := hs.proof_cont (k' := k') h.thr_s hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  rw [← hσ₀] at hstep₁
  -- the step, without the other side of the part
  obtain ⟨S₁, c', p', pf', hstep₀, ht₂, hpf', e₁, hsa'⟩ := hstep₁.unframeRev ht₀ h.split hgf hF₀ hsa
    hd hnrb hnsb
  have e₂ := congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.pool.val t) e₁
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj
    ((FMap.val_insert_self _ _ _).symm.trans (e₂.trans (FMap.val_insert_self _ _ _))))
  -- the step of the child
  obtain ⟨τ₁, hstep, hA₁⟩ := Step.carry_ren
    (R := FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u))
    (g' := g) (s' := a) proof_fjl_carries_up
    (fun c p hR => ⟨(hR.1.proof_setThr_left h.ne c p).proof_setThr_right c p,
      (FMap.val_insert_of_ne _ h.ne.symm _).trans hR.2.1,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm⟩)
    hstep₀ hA
    (by
      show τ.toTbl = S₀.toTbl.thIns a (Q, .running)
      rw [h.fj.tbl, hS₀]
      rfl)
    haB (fun c p hc => h.proof_no_hdl hF (h.thr_a.trans (ht₀.symm.trans hc)) h.ne)
    (h.thr_a.trans ht₀.symm)
    (fun v p e => hnrb v (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun κ p e => hnsb κ (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF₀.prod
      refine ⟨z', hF.prod, ez.symm, fun b hbB hb hb' => ?_⟩
      rw [er, FMap.dom_insert] at hb'
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact haB (e ▸ hbB)
      · exact hb hb')
    (fun b hb hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ht₀)
      have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
      refine ⟨fun hm => hbp ?_, ?_, hbt, hba⟩
      · rw [hS₀]
        show b ∈ insert t σ.pool.dom
        exact Finset.mem_insert_of_mem ((h.fj.proof_mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
          (FMap.mem_dom_of_eq_some h.thr_t) hba).1 hm)
      · rw [h.fj.out]
        rw [hS₀] at hbo
        exact hbo)
  have hσ' : σ' = S₁.setThr t (Tree.bind (κ b) k) p₁ := by
    rw [← Cfg.setThr_self ht₁, ← Cfg.setThr_setThr σ' t (Tree.bind (κ b) k') _ p₁,
      e₁, Cfg.setThr_setThr]
  refine ⟨τ₁, α, κ, b, p', p₁, hxe, hstep, ⟨?_, ?_, hA₁.2.1, ?_, ?_, h.hd, h.ne⟩, ?_⟩
  · rw [hσ']
    exact hA₁.1.proof_setThr_left h.ne _ _
  · exact ht₁
  · rw [hA₁.2.2, ht₂, hc']
  · rw [hp']
    exact hpf'
  · rw [hc']
    exact hsa'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FJThr.proof_step_other_down (h : FJThr a t Q cs ct ca pp pp' px ps σ τ)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hst : s ≠ t) (hsa : s ≠ a)
    (haB : a ∉ B) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧
      Step M sem σ g s B N σ' ∧ FJThr a t Q cs ct ca pp pp' px ps σ' τ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.proof_fits_down hF
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some h.thr_s
  have htm' : t ∈ τ.pool.dom := FMap.mem_dom_of_eq_some h.thr_t
  obtain ⟨σ₁, hstep, hL⟩ := Step.carry_th
    (R := fun τ σ => FJL a t Q (ThrL cs ct ca pp' px ps) σ τ) (g' := g) proof_fjl_carries_down
    hs h.proof_toL ⟨hst, hsa⟩
    (by
      show σ.toTbl = τ.toTbl.thDel a
      rw [h.fj.tbl, Tbl.thDel_thIns_self]
      exact (Tbl.proof_thDel_of_none h.fj.na).symm)
    hsa haB (fun c p hc => h.proof_no_hdl hF hc hst) (h.fj.thr s hst hsa).symm (h.fj.tok s hsa).symm
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF.prod
      exact ⟨z, hFσ.prod, ez, fun b _ hb hb' => hb (by
        rw [er, FMap.dom_insert]
        exact Finset.mem_insert_of_mem hb')⟩)
    (fun b _ hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ htm')
      have hba : b ≠ a := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some h.thr_a)
      exact ⟨fun hm => hbp ((h.fj.proof_mem_pool htm htm' hba).2 hm), by rw [← h.fj.out]; exact hbo, hbt,
        hba⟩)
    (fun c p r' _ hr => by
      refine ⟨r', by rw [← h.fj.rest]; exact hr, (h.fj.proof_dropThr hsa).proof_setRest r', ?_⟩
      show ThrL cs ct ca pp' px ps ((σ.pool.erase s).val t) ((τ.pool.erase s).val t)
        ((τ.pool.erase s).val a)
      rw [FMap.val_erase_of_ne _ hst.symm, FMap.val_erase_of_ne _ hst.symm,
        FMap.val_erase_of_ne _ hsa.symm]
      exact h.proof_toL.2)
  exact ⟨σ₁, z, hFσ, ez, hstep, FJThr.proof_ofL hL h.split h.hd h.ne⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FJThr.proof_step_other_up (h : FJThr a t Q cs ct ca pp pp' px ps σ τ)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem σ g s B N σ') (hst : s ≠ t)
    (haB : a ∉ B) :
    ∃ τ' : Cfg 𝔸 S W Fml X, Step M sem τ g s B N τ' ∧
      FJThr a t Q cs ct ca pp pp' px ps σ' τ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.proof_fits_down hF
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some h.thr_s
  have htm' : t ∈ τ.pool.dom := FMap.mem_dom_of_eq_some h.thr_t
  have hsa : s ≠ a := fun e => FMap.not_mem_dom_iff.2 h.fj.no_a (e ▸ hs.mem_pool)
  obtain ⟨τ₁, hstep, hL⟩ := Step.carry_th
    (R := FJL a t Q (ThrL cs ct ca pp' px ps)) (g' := g) proof_fjl_carries_up
    hs h.proof_toL ⟨hst, hsa⟩ h.fj.tbl hsa haB
    (fun c p hc => h.proof_no_hdl hF ((h.fj.thr s hst hsa).trans hc) hst) (h.fj.thr s hst hsa)
    (h.fj.tok s hsa)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hFσ.prod
      refine ⟨z', hF.prod, ez.symm, fun b hbB hb hb' => ?_⟩
      rw [er, FMap.dom_insert] at hb'
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact haB (e ▸ hbB)
      · exact hb hb')
    (fun b hb hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ htm)
      have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
      exact ⟨fun hm => hbp ((h.fj.proof_mem_pool htm htm' hba).1 hm), by rw [h.fj.out]; exact hbo, hbt,
        hba⟩)
    (fun c p r' _ hr => by
      refine ⟨r', by rw [h.fj.rest]; exact hr, (h.fj.proof_dropThr hsa).proof_setRest r', ?_⟩
      show ThrL cs ct ca pp' px ps ((σ.pool.erase s).val t) ((τ.pool.erase s).val t)
        ((τ.pool.erase s).val a)
      rw [FMap.val_erase_of_ne _ hst.symm, FMap.val_erase_of_ne _ hst.symm,
        FMap.val_erase_of_ne _ hsa.symm]
      exact h.proof_toL.2)
  exact ⟨τ₁, hstep, FJThr.proof_ofL hL h.split h.hd h.ne⟩

end Mid

end Pool

end SSA
