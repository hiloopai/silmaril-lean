module

public import Silmaril.SSA.LocalDivergence.Relay.Start.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.SSA.LocalDivergence.Relay.Bound.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

/-!
# Finite target runs in Neel Krishnaswami's pool calculus

Once the first credential has a name, the parent has a finite bound on
rounds. A fork can add an arbitrarily large worker budget. We therefore
order the parent budget and the sum of worker budgets lexicographically.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Negative
open Nom Pool SepAlg
open scoped ProdAlg

variable {σ σ' : Config Unit} {p z : PartR} {t y : ℤ} {B D N : Finset ℤ}
  {k n : ℕ} {c : Code Unit}

/-! ## Workers

Count the handshake tasks and the remaining levels of the worker's own
credential. A read either advances to a smaller task or blocks.
-/

private def tasks (k : ℕ) : Task → ℕ
  | .start _ => k + 3
  | .awaitKey => k + 2
  | .awaitId _ => k + 1
  | .check _ _ j => k - j

private def fuel (k : ℕ) : Phase → ℕ
  | .make _ _ a => 6 * tasks k a + 6
  | .collect _ _ a _ => 6 * tasks k a + 5
  | .write _ a => 6 * tasks k a + 4
  | .give _ a => 6 * tasks k a + 3
  | .take a => 6 * tasks k a + 2
  | .look a => 6 * tasks k a + 1
  | .blocked => 0

private theorem respond_lt {w : Worker} (hw : w.credit = .inl k) (a : Task) (m : Msg) :
    fuel k (respond w a m) < fuel k (.look a) := by
  cases a with
  | start b =>
    cases b <;> simp only [respond, issue, hw, decide_eq_true_eq]
    all_goals (try split) <;> simp only [fuel, tasks] <;> omega
  | awaitKey | awaitId | check =>
    cases m <;> simp only [respond, issue, hw, decide_eq_true_eq]
    all_goals repeat' split
    all_goals simp only [fuel, tasks]; omega

private def Child (c : Code Unit) (n : ℕ) : Prop :=
  ∃ w k f, w.credit = .inl k ∧ c = work w f ∧ n = fuel k f

private theorem Child.ne_bot (h : Child c n) : c ≠ ⊥ := by
  obtain ⟨w, _, f, _, rfl, _⟩ := h
  exact work_ne_bot w f

private theorem Child.step (h : Child c n) (hs : Step engine sem σ emp t B N σ')
    (ht : σ.pool.val t = some (c, p)) :
    ∃ c' p' n', σ'.pool = σ.pool.insert t (c', p') ∧ Child c' n' ∧ n' < n := by
  obtain ⟨w, k, f, hw, rfl, rfl⟩ := h
  cases f with
  | take a =>
    rw [work_take] at ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs.acquire_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, .look a, hw, rfl, rfl⟩, Nat.lt_succ_self _⟩
  | look a =>
    rw [work_look] at ht
    obtain ⟨_, _, m, _, _, _, _, _, _, _, rfl⟩ := hs.base_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, respond w a m, hw, rfl, rfl⟩, respond_lt hw a m⟩
  | make x j a =>
    rw [work_make] at ht
    obtain ⟨ℓ, _, _, _, _, _, _, rfl⟩ := hs.newlock_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, .collect x j a ℓ, hw, rfl, rfl⟩, Nat.lt_succ_self _⟩
  | collect x j a ℓ =>
    rw [work_collect] at ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs.acquire_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, .write _ a, hw, rfl, rfl⟩, Nat.lt_succ_self _⟩
  | write m a =>
    rw [work_write] at ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.base_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, .give m a, hw, rfl, rfl⟩, Nat.lt_succ_self _⟩
  | give m a =>
    rw [work_give] at ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs.release_inv ht
    exact ⟨_, _, _, rfl, ⟨w, k, .take a, hw, rfl, rfl⟩, Nat.lt_succ_self _⟩
  | blocked =>
    rw [work_blocked] at ht
    obtain ⟨_, _, b, _⟩ := hs.base_inv ht
    exact PEmpty.elim b

private abbrev Threads := FMap ℤ (Code Unit × PartR)

private def Children (pool : Threads) (cost : ℤ → ℕ) : Prop :=
  ∀ {t c p}, t ≠ seed → pool.val t = some (c, p) → Child c (cost t)

variable {pool : Threads} {cost : ℤ → ℕ}

private theorem Children.set_parent (h : Children pool cost) (e : Code Unit × PartR) :
    Children (pool.insert seed e) cost := by
  intro u d r hu he
  rw [FMap.val_insert_of_ne _ hu] at he
  exact h hu he

private theorem Children.insert (h : Children pool cost) (hc : Child c n) :
    Children (pool.insert t (c, p)) (Function.update cost t n) := by
  intro u d r hu he
  by_cases hut : u = t
  · subst u
    rw [FMap.val_insert_self] at he
    cases Option.some.inj he
    rw [Function.update_self]
    exact hc
  · rw [FMap.val_insert_of_ne _ hut] at he
    rw [Function.update_of_ne hut]
    exact h hu he

private theorem Children.step (h : Children σ.pool cost) (hs : Step engine sem σ emp t B N σ')
    (hne : t ≠ seed) :
    ∃ cost', σ'.pool.val seed = σ.pool.val seed ∧ Children σ'.pool cost' ∧
      σ'.pool.dom.sum cost' < σ.pool.dom.sum cost := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp hs.mem_pool
  obtain ⟨d, r, n, he, hd, hn⟩ := (h hne ht).step hs ht
  rw [he]
  refine ⟨_, FMap.val_insert_of_ne _ hne.symm _, h.insert hd, ?_⟩
  rw [FMap.dom_insert, Finset.insert_eq_of_mem hs.mem_pool]
  refine Finset.sum_lt_sum ?_ ⟨t, hs.mem_pool, by rwa [Function.update_self]⟩
  intro u _
  by_cases hut : u = t
  · subst u
    rw [Function.update_self]
    exact hn.le
  · rw [Function.update_of_ne hut]

/-! ## Parent

A proof on the free channel carries a held certificate. On acquisition
the parent takes the exclusive register, so the subsequent read tests
exactly the message whose certificate was checked against the bound.
-/

private def Channel (σ : Config Unit) : Prop :=
  ∀ {f e}, σ.lk.val wire = some (f, e) → f = .channel

private theorem Channel.step (hc : Channel σ) (hs : Step engine sem σ emp t B N σ')
    (hw : wire ∉ B) : Channel σ' := by
  intro f e he
  obtain ⟨d, hd⟩ := lock_origin hs hw he
  exact hc hd

private theorem acquired {r p' : PartR} {T : Tbl ℤ World Formula} {a : Tag}
    (hc : Channel σ) (hf : FitsAt sem σ emp z) (hb : Bounded σ.toTbl a.2 seed k)
    (ha : TAct sem σ.toTbl p (.acquire wire r) T p') :
    ∃ m, p'.1 = some ⟨m⟩ ∧ (accepts a m → a.1 < k) := by
  obtain ⟨_, _, _, _, _, hl, _, hj, _⟩ := ha.acquire_inv
  rw [hc hl] at hl
  obtain ⟨m, rfl⟩ := hf.good.free _ _ _ hl
  refine ⟨m, payload_sub (Sub.of_join_right hj), ?_⟩
  intro hm
  cases m with
  | proof ℓ u x j =>
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hm
    exact hb.channel ⟨z, hf⟩ hl
  | idle | hello | key => cases hm

/-- A round has six instructions. Another round can begin only after
acceptance of the current level, strictly below the bound. -/
private inductive Remaining (y : ℤ) (k : ℕ) : Parent → PartR → ℕ → Prop where
  | pick {a p} : a.1 ≠ 0 → a.2 = y →
      Remaining y k (.pick a none) p (6 * (k - a.1) + 6)
  | mint {a x j p} : a.1 ≠ 0 → a.2 = y →
      Remaining y k (.mint a x (.inl j)) p (6 * (k - a.1) + 5)
  | fork {a w j p} : (updated a w.id).2 = y → w.credit = .inl j →
      Remaining y k (.fork a w) p (6 * (k - a.1) + 4)
  | take {a x p} : a.2 = y →
      Remaining y k (.take a x) p (6 * (k - a.1) + 3)
  | look {a x p m} : a.2 = y → p.1 = some ⟨m⟩ → (accepts a m → a.1 < k) →
      Remaining y k (.look a x) p (6 * (k - a.1) + 2)
  | give {a x p} : a.2 = y → a.1 < k →
      Remaining y k (.give a x) p (6 * (k - a.1) + 1)
  | blocked {p : PartR} : Remaining y k .blocked p 0

private structure Ranked (pool : Threads) (y : ℤ) (k n : ℕ) (cost : ℤ → ℕ) : Prop where
  head : ∃ a p, pool.val seed = some (parent loopT a, p) ∧ Remaining y k a p n
  workers : Children pool cost

private theorem Children.ranked (h : Children pool cost) {a : Parent} (hr : Remaining y k a p n) :
    Ranked (pool.insert seed (parent loopT a, p)) y k n cost :=
  ⟨⟨a, p, FMap.val_insert_self .., hr⟩, h.set_parent _⟩

private theorem Ranked.not_bot (h : Ranked σ.pool y k n cost) : ¬ σ.AtBot := by
  rintro ⟨u, r, hu⟩
  by_cases he : u = seed
  · subst u
    obtain ⟨a, p, hp, _⟩ := h.head
    exact parent_ne_bot loopT a loopT_ne_bot (congrArg Prod.fst (Option.some.inj (hp.symm.trans hu)))
  · exact (h.workers he hu).ne_bot rfl

private theorem Ranked.parent_step (h : Ranked σ.pool y k n cost) (hc : Channel σ)
    (hf : FitsAt sem σ emp z) (hb : Bounded σ.toTbl y seed k)
    (hs : Step engine sem σ emp seed B N σ') :
    ∃ n' cost', Ranked σ'.pool y k n' cost' ∧ n' < n := by
  obtain ⟨⟨a, p, ht, hr⟩, hl⟩ := h
  cases hr with
  | pick h0 hy =>
    rw [parent_pick] at ht
    obtain ⟨x, j, _, rfl⟩ := chooseKey_inv hs ht
    exact ⟨_, _, hl.ranked (.mint h0 hy), Nat.lt_succ_self _⟩
  | mint h0 hy =>
    rw [parent_mint] at ht
    obtain ⟨u, _, _, _, _, _, _, rfl⟩ := hs.newlock_inv ht
    refine ⟨_, _, hl.ranked (.fork ?_ rfl), Nat.lt_succ_self _⟩
    simpa only [updated, ite_eq_right h0] using hy
  | fork hy hw =>
    rw [parent_fork] at ht
    obtain ⟨pc, _, _, _, u, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.fork_inv ht
    exact ⟨_, _, Children.ranked (hl.insert ⟨_, _, _, hw, rfl, rfl⟩) (.take hy),
      Nat.lt_succ_self _⟩
  | take hy =>
    rw [parent_take] at ht
    obtain ⟨_, _, _, _, _, ha, rfl⟩ := hs.acquire_inv ht
    obtain ⟨m, he, hm⟩ := acquired hc hf (hy.symm ▸ hb) ha
    exact ⟨_, _, hl.ranked (.look hy he hm), Nat.lt_succ_self _⟩
  | @look a x _ m hy he hm =>
    rw [parent_look] at ht
    obtain ⟨_, _, rfl⟩ := read_inv hs ht he
    by_cases ok : accepts a m
    · simp only [ite_eq_left ok]
      exact ⟨_, _, hl.ranked (.give hy (hm ok)), Nat.lt_succ_self _⟩
    · simp only [ite_eq_right ok]
      exact ⟨0, _, hl.ranked .blocked, Nat.zero_lt_succ _⟩
  | @give a x _ hy hn =>
    rw [parent_give, parent_finish, loopT_eq] at ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs.release_inv ht
    refine ⟨_, _, hl.ranked (.pick (a := advance a) (Nat.succ_ne_zero _) hy), ?_⟩
    simp only [advance]
    omega
  | blocked => exact (blocked_inv hs ht).elim

/-! ## The whole pool -/

private theorem next_step (hd : DivG engine sem emp D σ) (hn : ¬ σ.AtBot) :
    ∃ t B N z σ', FitsAt sem σ emp z ∧ Step engine sem σ emp t B N σ' ∧
      Disjoint B D ∧ DivG engine sem emp (D ∪ N ∪ supp z.1) σ' := by
  obtain ⟨I, h, next⟩ := hd
  rcases next D σ h with hb | ⟨_, _, _, hg, h'⟩
  · exact (hn hb).elim
  cases hg with
  | mk hf hs hd =>
    exact ⟨_, _, _, _, _, hf, hs, hd.mono_right Finset.subset_union_left, I, h', next⟩

private theorem Ranked.not_div {σ : Config Unit} {D : Finset ℤ} {n : ℕ} {cost : ℤ → ℕ}
    (h : Ranked σ.pool y k n cost) (hc : Channel σ)
    (hb : Bounded σ.toTbl y seed k) (hy : y ∈ D) (hw : wire ∈ D)
    (hd : DivG engine sem emp D σ) : False := by
  obtain ⟨t, B, N, z, σ', hf, hs, fresh, hd'⟩ := next_step hd h.not_bot
  have hk : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hc' : Channel σ' := hc.step hs (Finset.disjoint_right.mp fresh hw)
  have hb' := hb.step hf hs (Finset.disjoint_right.mp fresh hy)
  by_cases he : t = seed
  · subst t
    obtain ⟨n', cost', h', hn⟩ := h.parent_step hc hf hb hs
    exact h'.not_div hc' hb' (hk hy) (hk hw) hd'
  · obtain ⟨cost', ht, hl, hn⟩ := Children.step h.workers hs he
    have h' : Ranked σ'.pool y k n cost' := ⟨ht.symm ▸ h.head, hl⟩
    exact h'.not_div hc' hb' (hk hy) (hk hw) hd'
termination_by (n, σ.pool.dom.sum cost)

/-- Until the first credential allocation the parent is the only thread. -/
private theorem alone {a : Parent} (hp : σ.pool = FMap.single seed (parent loopT a, p))
    (hd : DivG engine sem emp D σ) :
    ∃ B N z σ', Step engine sem σ emp seed B N σ' ∧ Disjoint B D ∧
      DivG engine sem emp (D ∪ N ∪ supp (z : PartR).1) σ' := by
  have hn : ¬ σ.AtBot := by
    rintro ⟨u, r, hu⟩
    rw [hp] at hu
    by_cases he : u = seed
    · subst u
      rw [FMap.val_single_self] at hu
      exact parent_ne_bot loopT a loopT_ne_bot (congrArg Prod.fst (Option.some.inj hu))
    · rw [FMap.val_single_of_ne he] at hu
      cases hu
  obtain ⟨u, B, N, z, σ', _, hs, fresh, hd'⟩ := next_step hd hn
  have he : u = seed := by simpa [hp] using hs.mem_pool
  exact ⟨_, _, _, _, he ▸ hs, fresh, hd'⟩

private theorem after_pick {x : ℤ} {j : ℕ}
    (hp : σ.pool = FMap.single seed (parent loopT (.mint (0, seed) x (.inl j)), p))
    (hw : wire ∈ D) (hc : Channel σ) (hd : DivG engine sem emp D σ) : False := by
  obtain ⟨_, _, z, σ', hs, fresh, hd'⟩ := alone hp hd
  have ht : σ.pool.val seed = some (parent loopT (.mint (0, seed) x (.inl j)), p) := by
    rw [hp, FMap.val_single_self]
  rw [parent_mint] at ht
  obtain ⟨y, r, q, T, _, rfl, ha, he⟩ := hs.newlock_inv ht
  have hy : σ'.lk.val y = some (.credential (.inl j), .free r) := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := ha.newlock_inv
    rw [he]
    exact FMap.val_insert_self ..
  obtain ⟨k, hb⟩ := exists_bounded (T := σ'.toTbl) (y := y) (x := seed) (by simp [hy])
  have hl : Children σ.pool (fun _ => 0) := by
    intro u d s hu he'
    rw [hp, FMap.val_single_of_ne hu] at he'
    cases he'
  have hr : Ranked σ'.pool y k (6 * k + 4) (fun _ => 0) := by
    rw [he]
    exact hl.ranked (.fork (a := (0, seed)) (w := ⟨y, x, .inl j⟩) rfl rfl)
  exact hr.not_div (hc.step hs (Finset.disjoint_right.mp fresh hw)) hb
    (by simp) (by simp [hw]) hd'

public theorem target_not_divAt :
    ¬ DivAt engine sem still params (start (Tree.dagger target (project initial))) () () := by
  intro hd
  have hg := divAt_still_iff.mp hd
  change DivG engine sem emp params (start (loopT (0, seed) seed)) at hg
  rw [loopT_eq] at hg
  let a := Parent.pick (0, seed) none
  let c := parent loopT a
  let p := handling wire 0 false
  have hp : (start c).pool = FMap.single seed (parent loopT a, p) := rfl
  obtain ⟨_, _, _, _, hs, _, hd'⟩ := alone hp hg
  have ht : (start c).pool.val seed = some (parent loopT (.pick (0, seed) none), p) :=
    FMap.val_single_self ..
  rw [parent_pick] at ht
  obtain ⟨x, j, _, rfl⟩ := chooseKey_inv hs ht
  refine after_pick (p := p) (x := x) (j := j) ?_ (by simp [params]) ?_ hd'
  · exact fmap_single_insert ..
  · intro f e he
    change startTbl.lk.val wire = some (f, e) at he
    simp only [startTbl, Tbl.lkIns, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at he
    exact he.1.symm

end SSA.LocalDivergence.Relay.Proofs.Negative
