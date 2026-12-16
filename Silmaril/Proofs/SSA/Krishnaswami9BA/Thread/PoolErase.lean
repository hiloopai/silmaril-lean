module

public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolErase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

theorem proof_acc_update {ι α : Type*} [DecidableEq ι] (r : α → α → Prop) (s : Finset ι) :
    ∀ f : ι → α, (∀ i ∈ s, Acc r (f i)) →
      Acc (fun g f : ι → α => ∃ i ∈ s, ∃ y, r y (f i) ∧ g = Function.update f i y) f := by
  induction s using Finset.induction_on with
  | empty =>
    intro f _
    exact ⟨_, fun g ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    intro f hf
    have hfi := hf i (Finset.mem_insert_self i s)
    generalize hx : f i = x at hfi
    induction hfi generalizing f with
    | intro x hacc ihx =>
      have hrest := ih f fun j hj => hf j (Finset.mem_insert_of_mem hj)
      induction hrest with
      | intro f _ ihf =>
        refine Acc.intro _ ?_
        rintro g ⟨j, hj, y, hy, rfl⟩
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · rw [hx] at hy
          refine ihx y hy _ (fun l hl => ?_) (Function.update_self _ _ _)
          by_cases hl' : l = j
          · subst hl'
            rw [Function.update_self]
            exact hacc y hy
          · rw [Function.update_of_ne hl']
            exact hf l hl
        · have hne : i ≠ j := fun e => hi (e ▸ hj')
          refine ihf _ ⟨j, hj', y, hy, rfl⟩ (fun l hl => ?_) ?_
          · by_cases hl' : l = j
            · subst hl'
              rw [Function.update_self]
              exact (hf l hl).inv hy
            · rw [Function.update_of_ne hl']
              exact hf l hl
          · rw [Function.update_of_ne hne]
            exact hx

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_not_obAct_inr (G : S.Kind → Prop) (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k) :
    ¬ obAct 𝔸 S G ⟨.inr k, v⟩ := fun h => h

variable {G : S.Kind → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Tree.Erases.proof_ended {c c' : Tree (thrSig 𝔸 S).R X}
    (h : Tree.Erases (obAct 𝔸 S G) c c') (hc : Ended c) : Ended c' := by
  rcases hc with ⟨x, rfl⟩ | ⟨κ, rfl⟩
  · exact Or.inl ⟨x, h.of_ret⟩
  · obtain ⟨κ', rfl, -⟩ := h.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨κ', rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Tree.Erases.proof_ended_left {c c' : Tree (thrSig 𝔸 S).R X}
    (h : Tree.Erases (obAct 𝔸 S G) c c') (hn : ¬ Tree.IsOb (obAct 𝔸 S G) c) (hc : Ended c') :
    Ended c := by
  rcases hc with ⟨x, rfl⟩ | ⟨κ', rfl⟩
  · exact Or.inl ⟨x, h.eq_ret hn⟩
  · obtain ⟨-, κ, rfl, -⟩ := h.eq_node hn
    exact Or.inr ⟨κ, rfl⟩

omit [Infinite 𝔸] in
theorem St.proof_hasSupp_tree {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (h : σ.tree i = some t) : HasSupp t := by
  cases i with
  | inl a =>
    rw [St.tree_inl] at h
    cases hv : σ.thr.val a with
    | none =>
      rw [hv] at h
      cases h
    | some e =>
      rw [hv] at h
      obtain rfl := Option.some.inj h
      exact e.1.2
  | inr u =>
    obtain rfl := Option.some.inj h
    exact σ.main.2

theorem proof_hasSupp_sub {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : HasSupp (Tree.node a κ)) (b : (thrSig 𝔸 S).R a) : HasSupp (κ b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, Tree.supports_node_sub hs b⟩

namespace PErases

variable {σ τ σ' τ' : St 𝔸 S X}

omit [Infinite 𝔸] in
theorem proof_right (h : PErases G σ τ) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some t) :
    ∃ t', τ.tree i = some t' ∧ Tree.Erases (obAct 𝔸 S G) t t' := by
  have hi : i ∈ τ.threads := by
    rw [← h.threads]
    exact St.mem_threads.2 ⟨t, ht⟩
  obtain ⟨t', ht'⟩ := St.mem_threads.1 hi
  exact ⟨t', ht', h.tree i t t' ht ht'⟩

omit [Infinite 𝔸] in
theorem proof_left (h : PErases G σ τ) {i : Thr 𝔸} {t' : Tree (thrSig 𝔸 S).R X}
    (ht' : τ.tree i = some t') :
    ∃ t, σ.tree i = some t ∧ Tree.Erases (obAct 𝔸 S G) t t' := by
  have hi : i ∈ σ.threads := by
    rw [h.threads]
    exact St.mem_threads.2 ⟨t', ht'⟩
  obtain ⟨t, ht⟩ := St.mem_threads.1 hi
  exact ⟨t, ht, h.tree i t t' ht ht'⟩

omit [Infinite 𝔸] in
theorem proof_setTree (h : PErases G σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t t' : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) (ht' : HasSupp t')
    (he : Tree.Erases (obAct 𝔸 S G) t t') : PErases G (σ.setTree i t) (τ.setTree i t') where
  threads := by rw [St.threads_setTree, St.threads_setTree, h.threads]
  tree := fun j u u' hu hu' => by
    by_cases hj : j = i
    · subst hj
      rw [St.tree_setTree_self hi ht] at hu
      rw [St.tree_setTree_self (h.threads ▸ hi) ht'] at hu'
      obtain rfl := Option.some.inj hu
      obtain rfl := Option.some.inj hu'
      exact he
    · rw [St.tree_setTree_of_ne hj] at hu hu'
      exact h.tree j u u' hu hu'
  mode := fun a => by rw [St.mode_setTree, St.mode_setTree, h.mode]
  lk := by rw [St.lk_setTree, St.lk_setTree, h.lk]

omit [Infinite 𝔸] in
theorem proof_setTree_left (h : PErases G σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t)
    (he : ∀ t', τ.tree i = some t' → Tree.Erases (obAct 𝔸 S G) t t') :
    PErases G (σ.setTree i t) τ where
  threads := by rw [St.threads_setTree, h.threads]
  tree := fun j u u' hu hu' => by
    by_cases hj : j = i
    · subst hj
      rw [St.tree_setTree_self hi ht] at hu
      obtain rfl := Option.some.inj hu
      exact he u' hu'
    · rw [St.tree_setTree_of_ne hj] at hu
      exact h.tree j u u' hu hu'
  mode := fun a => by rw [St.mode_setTree, h.mode]
  lk := by rw [St.lk_setTree, h.lk]

omit [Infinite 𝔸] in
theorem proof_addThr (h : PErases G σ τ) (a : 𝔸) {t t' : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t)
    (ht' : HasSupp t') (he : Tree.Erases (obAct 𝔸 S G) t t') :
    PErases G (σ.addThr a t) (τ.addThr a t') where
  threads := by rw [St.threads_addThr, St.threads_addThr, h.threads]
  tree := fun j u u' hu hu' => by
    by_cases hj : j = Sum.inl a
    · subst hj
      rw [St.tree_addThr_self _ _ ht] at hu
      rw [St.tree_addThr_self _ _ ht'] at hu'
      obtain rfl := Option.some.inj hu
      obtain rfl := Option.some.inj hu'
      exact he
    · rw [St.tree_addThr_of_ne hj] at hu hu'
      exact h.tree j u u' hu hu'
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne hb, St.mode_addThr_of_ne hb, h.mode]
  lk := by rw [St.lk_addThr, St.lk_addThr, h.lk]

omit [Infinite 𝔸] in
theorem proof_dropThr (h : PErases G σ τ) (a : 𝔸) : PErases G (σ.dropThr a) (τ.dropThr a) where
  threads := by rw [St.threads_dropThr, St.threads_dropThr, h.threads]
  tree := fun j u u' hu hu' => by
    by_cases hj : j = Sum.inl a
    · subst hj
      rw [St.tree_dropThr_self] at hu
      cases hu
    · rw [St.tree_dropThr_of_ne hj] at hu hu'
      exact h.tree j u u' hu hu'
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne hb, St.mode_dropThr_of_ne hb, h.mode]
  lk := by rw [St.lk_dropThr, St.lk_dropThr, h.lk]

omit [Infinite 𝔸] in
theorem proof_detach (h : PErases G σ τ) {a : 𝔸} (ha : Sum.inl a ∈ σ.threads) :
    PErases G (σ.detach a) (τ.detach a) where
  threads := by rw [St.threads_detach, St.threads_detach, h.threads]
  tree := fun j u u' hu hu' => by
    rw [St.tree_detach] at hu hu'
    exact h.tree j u u' hu hu'
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_detach_self (St.inl_mem_threads.1 ha),
        St.mode_detach_self (St.inl_mem_threads.1 (h.threads ▸ ha))]
    · rw [St.mode_detach_of_ne hb, St.mode_detach_of_ne hb, h.mode]
  lk := by rw [St.lk_detach, St.lk_detach, h.lk]

omit [Infinite 𝔸] in
theorem proof_setLock (h : PErases G σ τ) (ℓ : 𝔸) (s : LockSt) :
    PErases G (σ.setLock ℓ s) (τ.setLock ℓ s) where
  threads := by rw [St.threads_setLock, St.threads_setLock, h.threads]
  tree := fun j u u' hu hu' => by
    rw [St.tree_setLock] at hu hu'
    exact h.tree j u u' hu hu'
  mode := fun b => by rw [St.mode_setLock, St.mode_setLock, h.mode]
  lk := by rw [St.lk_setLock, St.lk_setLock, h.lk]

omit [Infinite 𝔸] in
theorem proof_dropLock (h : PErases G σ τ) (ℓ : 𝔸) : PErases G (σ.dropLock ℓ) (τ.dropLock ℓ) where
  threads := by rw [St.threads_dropLock, St.threads_dropLock, h.threads]
  tree := fun j u u' hu hu' => by
    rw [St.tree_dropLock] at hu hu'
    exact h.tree j u u' hu hu'
  mode := fun b => by rw [St.mode_dropLock, St.mode_dropLock, h.mode]
  lk := by rw [St.lk_dropLock, St.lk_dropLock, h.lk]

omit [Infinite 𝔸] in
theorem proof_init {c c' : Tree (thrSig 𝔸 S).R X} (hc : HasSupp c) (hc' : HasSupp c')
    (h : Tree.Erases (obAct 𝔸 S G) c c') : PErases G (St.init c) (St.init c') where
  threads := by rw [St.threads_init, St.threads_init]
  tree := fun j u u' hu hu' => by
    have hj : j ∈ (St.init c).threads := St.mem_threads.2 ⟨u, hu⟩
    rw [St.threads_init, Finset.mem_singleton] at hj
    subst hj
    rw [St.tree_init_main hc] at hu
    rw [St.tree_init_main hc'] at hu'
    obtain rfl := Option.some.inj hu
    obtain rfl := Option.some.inj hu'
    exact h
  mode := fun _ => rfl
  lk := rfl

omit [Infinite 𝔸] in
theorem proof_joinable_iff (h : PErases G σ τ) {a : 𝔸} : σ.Joinable a ↔ τ.Joinable a := by
  rw [St.joinable_iff, St.joinable_iff, h.mode]

omit [Infinite 𝔸] in
theorem proof_joinReady (h : PErases G σ τ) {a : 𝔸} (hj : σ.JoinReady a) : τ.JoinReady a := by
  obtain ⟨hm, t, ht, hE⟩ := St.joinReady_iff.1 hj
  obtain ⟨t', ht', he⟩ := h.proof_right ht
  exact St.joinReady_iff.2 ⟨(h.mode a).symm.trans hm, t', ht', he.proof_ended hE⟩

omit [Infinite 𝔸] in
theorem proof_joinReady_left (h : PErases G σ τ) (hset : Settled G σ τ) {a : 𝔸}
    (hj : τ.JoinReady a) : σ.JoinReady a := by
  obtain ⟨hm, t', ht', hE⟩ := St.joinReady_iff.1 hj
  obtain ⟨t, ht, he⟩ := h.proof_left ht'
  have hne : t' ≠ ⊥ := fun e => not_ended_bot (e ▸ hE)
  exact St.joinReady_iff.2 ⟨(h.mode a).trans hm, t, ht,
    he.proof_ended_left (hset _ t t' ht ht' hne) hE⟩

omit [Infinite 𝔸] in
theorem proof_done_right (h : PErases G σ τ) {x : X} (hx : σ.Done x) : τ.Done x := by
  obtain ⟨hm, hall⟩ := St.done_iff.1 hx
  obtain ⟨t', ht', he⟩ := h.proof_right hm
  refine St.done_iff.2 ⟨by rw [ht', he.of_ret], fun i u' hu' => ?_⟩
  obtain ⟨u, hu, he'⟩ := h.proof_left hu'
  exact he'.proof_ended (hall i u hu)

omit [Infinite 𝔸] in
theorem proof_done_left (h : PErases G σ τ) (hset : Settled G σ τ) {x : X} (hx : τ.Done x) :
    σ.Done x := by
  obtain ⟨hm, hall⟩ := St.done_iff.1 hx
  obtain ⟨t, ht, he⟩ := h.proof_left hm
  have hend : ∀ i u u', σ.tree i = some u → τ.tree i = some u' → u' ≠ ⊥ :=
    fun i u u' _ hu' e => not_ended_bot (e ▸ hall i u' hu')
  refine St.done_iff.2 ⟨by rw [ht, he.eq_ret (hset _ t _ ht hm (hend _ t _ ht hm))],
    fun i u hu => ?_⟩
  obtain ⟨u', hu', he'⟩ := h.proof_right hu
  exact he'.proof_ended_left (hset i u u' hu hu' (hend i u u' hu hu')) (hall i u' hu')

end PErases

namespace Machine

variable {M : Machine 𝔸 S W}

variable {σ τ σ' τ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸}

theorem Quiet.proof_trans {σ'' : St 𝔸 S X} (h : Quiet M σ w σ') (h' : Quiet M σ' w σ'') :
    Quiet M σ w σ'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

theorem Quiet.proof_exits {x : X} (h : Quiet M σ w σ') (hex : PoolExits M σ' w B x w') :
    PoolExits M σ w B x w' := by
  induction h with
  | refl => exact hex
  | step hs _ ih =>
    have := PoolExits.step hs (ih hex)
    rwa [Finset.empty_union] at this

theorem Quiet.proof_faults (h : Quiet M σ w σ') (hf : PoolFaults M σ' w) : PoolFaults M σ w := by
  induction h with
  | refl => exact hf
  | step hs _ ih =>
    obtain ⟨σ'', w'', hr, hf'⟩ := ih hf
    exact ⟨σ'', w'', .step hs hr, hf'⟩

theorem proof_not_poolFaults_step (hnf : ¬ PoolFaults M σ w) (hs : PoolStep M σ w B σ' w') :
    ¬ PoolFaults M σ' w' := by
  rintro ⟨σ'', w'', hr, hf⟩
  exact hnf ⟨σ'', w'', .step hs hr, hf⟩

end Machine

open Machine

namespace PErases

variable {M : Machine 𝔸 S W} {σ τ σ' τ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸}

theorem proof_step_left (hG : M.Stutters G) (h : PErases G σ τ) (hs : PoolStep M σ w B σ' w')
    (hB : Disjoint B (supp τ)) :
    (ObStep G σ σ' ∧ PErases G σ' τ ∧ w' = w ∧ B = ∅) ∨
      ∃ τ', PoolStep M τ w B τ' w' ∧ PErases G σ' τ' := by
  cases hs with
  | @base i k v κ _ _ _ b ht hact hd =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    have hsb := proof_hasSupp_sub (St.proof_hasSupp_tree ht) b
    by_cases hk : G k
    · obtain ⟨rfl, rfl⟩ := hG.same k v _ _ b _ hk hact
      exact Or.inl ⟨⟨i, k, v, κ, b, hk, ht, rfl⟩, h.proof_setTree_left hi hsb fun t'' e => by
        rw [ht'] at e
        obtain rfl := Option.some.inj e
        exact he.of_ob (show obAct 𝔸 S G ⟨.inl k, v⟩ from hk) b, rfl, rfl⟩
    · obtain ⟨κ', rfl, hκ⟩ := he.of_node (show ¬ obAct 𝔸 S G ⟨.inl k, v⟩ from hk)
      exact Or.inr ⟨_, PoolStep.base ht' hact hB,
        h.proof_setTree hi hsb (proof_hasSupp_sub (St.proof_hasSupp_tree ht') b) (hκ b)⟩
  | @fork i κ _ a ht ha haw =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    refine Or.inr ⟨_, PoolStep.fork ht' (Finset.disjoint_singleton_left.1 hB) haw, ?_⟩
    exact (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
      (hκ _)).proof_addThr a (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
      (hκ _)
  | @join i a κ _ ht hj =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨_, PoolStep.join ht' (h.proof_joinReady hj),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_dropThr a⟩
  | @detach i a κ _ ht hj =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact Or.inr ⟨_, PoolStep.detach ht' (h.proof_joinable_iff.1 hj),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_detach ha⟩
  | @newlock i κ _ ℓ ht hl hlw =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨_, PoolStep.newlock ht' (Finset.disjoint_singleton_left.1 hB) hlw,
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @acquire i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨_, PoolStep.acquire ht' (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @release i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨_, PoolStep.release ht' (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @destroy i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (proof_not_obAct_inr G _ _)
    exact Or.inr ⟨_, PoolStep.destroy ht' (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_dropLock ℓ⟩

theorem proof_step_right (h : PErases G σ τ) (hset : Settled G σ τ) (hs : PoolStep M τ w B τ' w')
    (hB : Disjoint B (supp σ)) : ∃ σ', PoolStep M σ w B σ' w' ∧ PErases G σ' τ' := by
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}, τ.tree i = some (Tree.node a κ') →
      i ∈ σ.threads ∧ ∃ κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X,
        σ.tree i = some (Tree.node a κ) ∧ ∀ b, Tree.Erases (obAct 𝔸 S G) (κ b) (κ' b) := by
    intro i a κ' ht'
    obtain ⟨t, ht, he⟩ := h.proof_left ht'
    obtain ⟨-, κ, rfl, hκ⟩ :=
      he.eq_node (hset i t _ ht ht' fun e => Tree.bot_ne_node a κ' e.symm)
    exact ⟨St.mem_threads.2 ⟨_, ht⟩, κ, ht, hκ⟩
  cases hs with
  | @base i k v κ' _ _ _ b ht' hact hd =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.base ht hact hB,
      h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) b) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') b)
        (hκ b)⟩
  | @fork i κ' _ a ht' ha haw =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.fork ht (Finset.disjoint_singleton_left.1 hB) haw,
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_addThr a (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _)
        (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _) (hκ _)⟩
  | @join i a κ' _ ht' hj =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.join ht (h.proof_joinReady_left hset hj),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_dropThr a⟩
  | @detach i a κ' _ ht' hj =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    have hj' := h.proof_joinable_iff.2 hj
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj'
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact ⟨_, PoolStep.detach ht hj',
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_detach ha⟩
  | @newlock i κ' _ ℓ ht' hl hlw =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.newlock ht (Finset.disjoint_singleton_left.1 hB) hlw,
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @acquire i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.acquire ht (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @release i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.release ht (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_setLock ℓ _⟩
  | @destroy i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, PoolStep.destroy ht (h.lk ▸ hl),
      (h.proof_setTree hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) _) (proof_hasSupp_sub (St.proof_hasSupp_tree ht') _)
        (hκ _)).proof_dropLock ℓ⟩

theorem proof_fault_left (h : PErases G σ τ) (hset : Settled G σ τ) (hf : PoolFault M τ w) :
    PoolFault M σ w := by
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}, τ.tree i = some (Tree.node a κ') →
      ∃ κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X, σ.tree i = some (Tree.node a κ) := by
    intro i a κ' ht'
    obtain ⟨t, ht, he⟩ := h.proof_left ht'
    obtain ⟨-, κ, rfl, -⟩ :=
      he.eq_node (hset i t _ ht ht' fun e => Tree.bot_ne_node a κ' e.symm)
    exact ⟨κ, ht⟩
  cases hf with
  | base ht' hstep =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .base ht hstep
  | join ht' hj =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .join ht fun hj' => hj (h.proof_joinable_iff.1 hj')
  | detach ht' hj =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .detach ht fun hj' => hj (h.proof_joinable_iff.1 hj')
  | acquire ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .acquire ht (h.lk ▸ hl)
  | release ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .release ht (h.lk ▸ hl)
  | destroy ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .destroy ht (h.lk ▸ hl)

theorem proof_settle_thread (hG : M.Stutters G) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hfin : Tree.ObFin (obAct 𝔸 S G) t) :
    ∀ σ : St 𝔸 S X, PErases G σ τ → ¬ PoolFaults M σ w → σ.tree i = some t →
      ∃ σ', Quiet M σ w σ' ∧ PErases G σ' τ ∧ (∀ j, j ≠ i → σ'.tree j = σ.tree j) ∧
        ∃ t', σ'.tree i = some t' ∧ ¬ Tree.IsOb (obAct 𝔸 S G) t' := by
  induction hfin with
  | @stop t hn => exact fun σ h _ ht => ⟨σ, .refl σ w, h, fun _ _ => rfl, t, ht, hn⟩
  | @step a κ ha _ ih =>
    intro σ h hnf ht
    obtain ⟨k | k, v⟩ := a
    swap
    · exact ha.elim
    have hne : M.step ⟨k, v⟩ w ≠ none := fun e => hnf ⟨σ, w, .refl σ w, .base ht e⟩
    obtain ⟨b, hact⟩ := hG.some k v w ha hne
    have hs : PoolStep M σ w ∅ (σ.setTree i (κ b)) w :=
      PoolStep.base ht hact (Finset.disjoint_empty_left _)
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    have hsb := proof_hasSupp_sub (St.proof_hasSupp_tree ht) b
    have h' : PErases G (σ.setTree i (κ b)) τ := h.proof_setTree_left hi hsb fun t' ht' => by
      obtain ⟨t'', ht'', he⟩ := h.proof_right ht
      rw [ht''] at ht'
      obtain rfl := Option.some.inj ht'
      exact he.of_ob ha b
    obtain ⟨σ', hq, hp, hoth, hthis⟩ :=
      ih b _ h' (proof_not_poolFaults_step hnf hs) (St.tree_setTree_self hi hsb)
    exact ⟨σ', .step hs hq, hp, fun j hj => by rw [hoth j hj, St.tree_setTree_of_ne hj], hthis⟩

theorem proof_settle (hG : M.Stutters G) (h : PErases G σ τ) (hnf : ¬ PoolFaults M σ w) :
    ∃ σ', Quiet M σ w σ' ∧ PErases G σ' τ ∧ Settled G σ' τ := by
  have key : ∀ s : Finset (Thr 𝔸), ∃ σ', Quiet M σ w σ' ∧ PErases G σ' τ ∧
      ∀ i ∈ s, ∀ t t', σ'.tree i = some t → τ.tree i = some t' → t' ≠ ⊥ →
        ¬ Tree.IsOb (obAct 𝔸 S G) t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨σ, .refl σ w, h, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s hi ih =>
      obtain ⟨σ₁, hq, hp, hs⟩ := ih
      have hnf₁ : ¬ PoolFaults M σ₁ w := fun hf => hnf (hq.proof_faults hf)
      by_cases hdone : ∀ t t', σ₁.tree i = some t → τ.tree i = some t' → t' ≠ ⊥ →
          ¬ Tree.IsOb (obAct 𝔸 S G) t
      · refine ⟨σ₁, hq, hp, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hdone
        · exact hs j hj
      · obtain ⟨t, t', ht, ht', hne⟩ :
            ∃ t t', σ₁.tree i = some t ∧ τ.tree i = some t' ∧ t' ≠ ⊥ := by
          by_contra hc
          exact hdone fun t t' ht ht' hne => (hc ⟨t, t', ht, ht', hne⟩).elim
        obtain ⟨σ₂, hq₂, hp₂, hoth, u, hu, hn⟩ :=
          proof_settle_thread hG ((hp.tree i t t' ht ht').fin hne) σ₁ hp hnf₁ ht
        refine ⟨σ₂, hq.proof_trans hq₂, hp₂, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · intro v v' hv _ _
          rw [hu] at hv
          obtain rfl := Option.some.inj hv
          exact hn
        · have hne' : j ≠ i := fun e => hi (e ▸ hj)
          intro v v' hv
          rw [hoth j hne'] at hv
          exact hs j hj v v' hv
  obtain ⟨σ', hq, hp, hs⟩ := key τ.threads
  exact ⟨σ', hq, hp, fun i t t' ht ht' => hs i (St.mem_threads.2 ⟨t', ht'⟩) t t' ht ht'⟩

/-- A chain of steps of the second pool, some of them no step, to a state that is done. -/
private theorem exits_of_chain_right {a a₁ : St 𝔸 S X × W} {B : Finset 𝔸}
    (h : Chain (fun (a : St 𝔸 S X × W) B a' => (a' = a ∧ B = ∅) ∨
      PoolStep M a.1 a.2 B a'.1 a'.2) a B a₁) {x : X} (hx : a₁.1.Done x) :
    PoolExits M a.1 a.2 B x a₁.2 := by
  induction h with
  | refl a => exact .done hx
  | step hT _ ih =>
    rcases hT with ⟨rfl, rfl⟩ | hs
    · rw [Finset.empty_union]
      exact ih hx
    · exact .step hs (ih hx)

/-- A chain of steps of the first pool, each followed by ghost steps, to a state that is done. -/
private theorem exits_of_chain_left {a a₁ : St 𝔸 S X × W} {B : Finset 𝔸}
    (h : Chain (fun (a : St 𝔸 S X × W) B a' => ∃ σ₁, PoolStep M a.1 a.2 B σ₁ a'.2 ∧
      Quiet M σ₁ a'.2 a'.1) a B a₁) {x : X} (hx : a₁.1.Done x) :
    PoolExits M a.1 a.2 B x a₁.2 := by
  induction h with
  | refl a => exact .done hx
  | step hT _ ih =>
    obtain ⟨σ₁, hs, hq⟩ := hT
    exact .step hs (hq.proof_exits (ih hx))

theorem proof_exits_right (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ) {x : X}
    (hex : PoolExits M σ w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M τ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  obtain ⟨B₁, x₁, w₁, σ₁, a₁, hch, ⟨hp₁, hw₁⟩, hdone, heq⟩ :=
    PoolExits.chain hE
      (R := fun σ w (a : St 𝔸 S X × W) => PErases G σ a.1 ∧ a.2 = w)
      (fun a => supp a.1)
      (fun a B a' => (a' = a ∧ B = ∅) ∨ PoolStep M a.1 a.2 B a'.1 a'.2)
      (by
        rintro σ w ⟨τ, _⟩ B σ' w' ⟨hp, rfl⟩ hs hd
        rcases hp.proof_step_left hG hs hd with ⟨-, hp', rfl, rfl⟩ | ⟨τ', hs', hp'⟩
        · exact ⟨(τ, _), Or.inl ⟨rfl, rfl⟩, hp', rfl⟩
        · exact ⟨(τ', w'), Or.inr hs', hp', rfl⟩)
      hex (a := (τ, w)) ⟨h, rfl⟩
  subst hw₁
  exact ⟨B₁, x₁, a₁.2, exits_of_chain_right hch (hp₁.proof_done_right hdone), heq⟩

theorem proof_exits_left (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ PoolFaults M σ w) {x : X} (hex : PoolExits M τ w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M σ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  obtain ⟨σ₀, hq₀, hp₀, hset₀⟩ := h.proof_settle hG hnf
  have hnf₀ : ¬ PoolFaults M σ₀ w := fun hf => hnf (hq₀.proof_faults hf)
  obtain ⟨B₁, x₁, w₁, τ₁, a₁, hch, ⟨hp₁, hset₁, hw₁, -⟩, hdone, heq⟩ :=
    PoolExits.chain hE
      (R := fun τ w (a : St 𝔸 S X × W) =>
        PErases G a.1 τ ∧ Settled G a.1 τ ∧ a.2 = w ∧ ¬ PoolFaults M a.1 a.2)
      (fun a => supp a.1)
      (fun a B a' => ∃ σ₁, PoolStep M a.1 a.2 B σ₁ a'.2 ∧ Quiet M σ₁ a'.2 a'.1)
      (by
        rintro τ w ⟨σ, _⟩ B τ' w' ⟨hp, hset, rfl, hnf⟩ hs hd
        obtain ⟨σ₁, hs₁, hp₁⟩ := hp.proof_step_right hset hs hd
        have hnf₁ := proof_not_poolFaults_step hnf hs₁
        obtain ⟨σ₂, hq, hp₂, hset₂⟩ := hp₁.proof_settle hG hnf₁
        exact ⟨(σ₂, w'), ⟨σ₁, hs₁, hq⟩, hp₂, hset₂, rfl, fun hf => hnf₁ (hq.proof_faults hf)⟩)
      hex (a := (σ₀, w)) ⟨hp₀, hset₀, rfl, hnf₀⟩
  subst hw₁
  exact ⟨B₁, x₁, a₁.2, hq₀.proof_exits (exits_of_chain_left hch (hp₁.proof_done_left hset₁ hdone)), heq⟩

theorem proof_faults_left (hE : M.Equivariant) (hG : M.Stutters G) :
    ∀ (n : ℕ) (σ τ : St 𝔸 S X) (w : W), PErases G σ τ → PoolFaultsIn M n τ w →
      PoolFaults M σ w
  | 0, σ, τ, w, h, hf => by
    by_cases hnf : PoolFaults M σ w
    · exact hnf
    obtain ⟨σ₀, hq, hp, hset⟩ := h.proof_settle hG hnf
    exact hq.proof_faults ⟨σ₀, w, .refl σ₀ w, hp.proof_fault_left hset hf⟩
  | n + 1, σ, τ, w, h, hf => by
    by_cases hnf : PoolFaults M σ w
    · exact hnf
    obtain ⟨σ₀, hq, hp, hset⟩ := h.proof_settle hG hnf
    obtain ⟨B, τ', w', hs, hd, hn⟩ := hf.avoid hE (supp σ₀)
    obtain ⟨σ₁, hs₁, hp₁⟩ := hp.proof_step_right hset hs hd
    obtain ⟨σ₂, w₂, hr, hf₂⟩ := proof_faults_left hE hG n σ₁ τ' w' hp₁ hn
    exact hq.proof_faults ⟨σ₂, w₂, .step hs₁ hr, hf₂⟩

theorem _root_.SSA.proof_acc_obStep {σ : St 𝔸 S X}
    (h : ∀ i t, σ.tree i = some t → Tree.ObFin (obAct 𝔸 S G) t) :
    Acc (fun σ' σ : St 𝔸 S X => ObStep G σ σ') σ := by
  let r : Option (Tree (thrSig 𝔸 S).R X) → Option (Tree (thrSig 𝔸 S).R X) → Prop :=
    fun y x => ∃ (a : (thrSig 𝔸 S).Act) (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X)
      (b : (thrSig 𝔸 S).R a), obAct 𝔸 S G a ∧ x = some (Tree.node a κ) ∧ y = some (κ b)
  have hr : ∀ t : Tree (thrSig 𝔸 S).R X, Tree.ObFin (obAct 𝔸 S G) t → Acc r (some t) := by
    intro t ht
    induction ht with
    | stop hn =>
      refine Acc.intro _ ?_
      rintro y ⟨a, κ, b, ha, e, -⟩
      exact (hn ⟨a, κ, ha, Option.some.inj e⟩).elim
    | step ha _ ih =>
      refine Acc.intro _ ?_
      rintro y ⟨a', κ', b, -, e, rfl⟩
      have e' := Option.some.inj e
      obtain rfl := Tree.node_act_inj e'
      obtain rfl := Tree.node_inj e'
      exact ih b
  have hacc := proof_acc_update r σ.threads σ.tree fun i _ => by
    cases ht : σ.tree i with
    | none =>
      refine Acc.intro _ ?_
      rintro y ⟨a, κ, b, -, e, -⟩
      cases e
    | some t => exact hr t (h i t ht)
  have key : ∀ f : Thr 𝔸 → Option (Tree (thrSig 𝔸 S).R X),
      Acc (fun g f : Thr 𝔸 → Option (Tree (thrSig 𝔸 S).R X) =>
        ∃ i ∈ σ.threads, ∃ y, r y (f i) ∧ g = Function.update f i y) f →
      ∀ σ₁ : St 𝔸 S X, σ₁.tree = f → σ₁.threads = σ.threads →
        Acc (fun σ' σ : St 𝔸 S X => ObStep G σ σ') σ₁ := by
    intro f hf
    induction hf with
    | intro f _ ih =>
      rintro σ₁ rfl hth
      refine Acc.intro _ ?_
      rintro σ₂ ⟨i, k, v, κ, b, hk, ht, rfl⟩
      have hi : i ∈ σ₁.threads := St.mem_threads.2 ⟨_, ht⟩
      refine ih _ ⟨i, hth ▸ hi, some (κ b), ⟨⟨.inl k, v⟩, κ, b, hk, ht, rfl⟩, ?_⟩ _ rfl
        ((St.threads_setTree _ _ _).trans hth)
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self,
          St.tree_setTree_self hi (proof_hasSupp_sub (St.proof_hasSupp_tree ht) b)]
      · rw [Function.update_of_ne hj, St.tree_setTree_of_ne hj]
  exact key _ hacc σ rfl rfl

theorem proof_diverges_right (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hd : M.withSched.Diverges (run σ) w) : PoolDiverges M τ w := by
  refine ⟨fun τ w => ∃ σ : St 𝔸 S X, PErases G σ τ ∧ M.withSched.Diverges (run σ) w,
    ⟨σ, h, hd⟩, ?_⟩
  rintro τ w ⟨σ, h, hd⟩
  by_cases hb : ∃ i, τ.tree i = some ⊥
  · exact Or.inl hb
  refine Or.inr ?_
  have hacc : Acc (fun σ' σ : St 𝔸 S X => ObStep G σ σ') σ := proof_acc_obStep fun i t ht => by
    obtain ⟨t', ht', he⟩ := h.proof_right ht
    exact he.fin fun e => hb ⟨i, e ▸ ht'⟩
  induction hacc with
  | intro σ _ ih =>
    rcases diverges_run_step hE hd (supp τ) with ⟨i, hi⟩ | ⟨B, σ', w', hs, hB, hd'⟩
    · obtain ⟨t', ht', he⟩ := h.proof_right hi
      exact (hb ⟨i, he.of_bot ▸ ht'⟩).elim
    · rcases h.proof_step_left hG hs hB with ⟨hob, h', rfl, -⟩ | ⟨τ', hs', h'⟩
      · exact ih σ' hob h' hd'
      · exact ⟨B, τ', w', hs', σ', h', hd'⟩

theorem proof_diverges_left (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ PoolFaults M σ w) (hd : M.withSched.Diverges (run τ) w) : PoolDiverges M σ w := by
  refine ⟨fun σ w => ∃ τ : St 𝔸 S X, PErases G σ τ ∧ ¬ PoolFaults M σ w ∧
    M.withSched.Diverges (run τ) w, ⟨τ, h, hnf, hd⟩, ?_⟩
  rintro σ w ⟨τ, h, hnf, hd⟩
  by_cases hob : ∃ i t, σ.tree i = some t ∧ Tree.IsOb (obAct 𝔸 S G) t
  · obtain ⟨i, _, ht, ⟨k | k, v⟩, κ, hk, rfl⟩ := hob
    swap
    · exact hk.elim
    have hne : M.step ⟨k, v⟩ w ≠ none := fun e => hnf ⟨σ, w, .refl σ w, .base ht e⟩
    obtain ⟨b, hact⟩ := hG.some k v w hk hne
    have hs : PoolStep M σ w ∅ (σ.setTree i (κ b)) w :=
      PoolStep.base ht hact (Finset.disjoint_empty_left _)
    refine Or.inr ⟨∅, _, w, hs, τ, ?_, proof_not_poolFaults_step hnf hs, hd⟩
    refine h.proof_setTree_left (St.mem_threads.2 ⟨_, ht⟩) (proof_hasSupp_sub (St.proof_hasSupp_tree ht) b)
      fun t' ht' => ?_
    obtain ⟨t'', ht'', he⟩ := h.proof_right ht
    rw [ht''] at ht'
    obtain rfl := Option.some.inj ht'
    exact he.of_ob hk b
  · have hset : Settled G σ τ := fun i t _ ht _ _ hI => hob ⟨i, t, ht, hI⟩
    rcases diverges_run_step hE hd (supp σ) with ⟨i, hi⟩ | ⟨B, τ', w', hs, hB, hd'⟩
    · obtain ⟨t, ht, he⟩ := h.proof_left hi
      exact Or.inl ⟨i, by rw [ht, he.eq_bot fun hI => hob ⟨i, t, ht, hI⟩]⟩
    · obtain ⟨σ', hs', h'⟩ := h.proof_step_right hset hs hB
      exact Or.inr ⟨B, σ', w', hs', τ', h', proof_not_poolFaults_step hnf hs', hd'⟩

theorem proof_out_eq (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ M.withSched.Faults (run σ) w) :
    M.withSched.out (run σ) w = M.withSched.out (run τ) w ∧
      ¬ M.withSched.Faults (run τ) w := by
  have hnf' : ¬ PoolFaults M σ w := fun hf => hnf ((faults_run_iff hE).2 hf)
  have hnfτ : ¬ M.withSched.Faults (run τ) w := fun hf => by
    obtain ⟨n, hn⟩ := ((faults_run_iff hE).1 hf).faultsIn
    exact hnf' (proof_faults_left hE hG n σ τ w h hn)
  refine ⟨out_eq_iff.2 ⟨⟨fun hf => (hnf hf).elim, fun hf => (hnfτ hf).elim⟩, fun _ =>
    ⟨fun o => ?_, ?_⟩⟩, hnfτ⟩
  · rw [exitsTo_run_iff hE, exitsTo_run_iff hE]
    constructor
    · rintro ⟨B, x, w', hex, rfl⟩
      obtain ⟨B₁, x₁, w₁, hex', e⟩ := h.proof_exits_right hE hG hex
      exact ⟨B₁, x₁, w₁, hex', e⟩
    · rintro ⟨B, x, w', hex, rfl⟩
      obtain ⟨B₁, x₁, w₁, hex', e⟩ := h.proof_exits_left hE hG hnf' hex
      exact ⟨B₁, x₁, w₁, hex', e⟩
  · exact ⟨fun hd => (diverges_run_iff hE).2 (h.proof_diverges_right hE hG hd),
      fun hd => (diverges_run_iff hE).2 (h.proof_diverges_left hE hG hnf' hd)⟩

end PErases

end SSA
