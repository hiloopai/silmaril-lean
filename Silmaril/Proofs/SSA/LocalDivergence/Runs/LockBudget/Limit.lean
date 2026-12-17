module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees

/-!
# One mark costs one release under every interleaving

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

private abbrev Code := (thr ℕ).Tr Unit
private abbrev State := Finset ℕ × Config × Phase

/-- Only the sender can touch the lock. Its peers may detach
and make internal choices arbitrarily often. -/
private def Peer (c : Code) := c = run (.spend 0) ∨ ∃ j, c = Child.detach j (run (.spend 0))

private def Controls (i : ℕ) (σ : Config) (c : Code) :=
  ∀ t d p, σ.pool.val t = some (d, p) → (t = i ∧ d = c) ∨ (t ≠ i ∧ Peer d)

private def Charged (σ : Config) := ∃ R, σ.lk.val 0 = some (R, .free (data (.num 1)))

variable {σ ρ : Config} {u : (thr ℕ).Tr Unit} {n k : ℕ} {s t : Finset ℕ × Config × Phase} {b : Bool}

private theorem put {i} (ctl : Controls i σ u) (c : Code) (p : Owned) : Controls i (σ.setThr i c p) c := by
  intro j d q h
  change (σ.pool.insert i _).val j = _ at h
  by_cases e : j = i
  · subst j
    rw [FMap.val_insert_self] at h
    exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  · rw [FMap.val_insert_of_ne _ e] at h
    exact .inr ((ctl _ _ _ h).resolve_left (fun x => e x.1))

private theorem peer_turn {g i j B N} (h : Step (model ℕ).Mt (thr ℕ).sem σ g j B N ρ)
    (ctl : Controls i σ u) (ne : j ≠ i) : Controls i ρ u ∧ ρ.lk = σ.lk := by
  have replace : ∀ p, Controls i (σ.setThr j (run (.spend 0)) p) u := by
    intro p v c r ht
    change (σ.pool.insert j _).val v = _ at ht
    by_cases e : v = j
    · subst v
      rw [FMap.val_insert_self] at ht
      exact .inr ⟨ne, .inl (Prod.mk.inj (Option.some.inj ht)).1.symm⟩
    · rw [FMap.val_insert_of_ne _ e] at ht
      exact ctl _ _ _ ht
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp h.mem_pool
  rcases ((ctl _ _ _ ht).resolve_left (fun x => ne x.1)).2 with eq | ⟨v, eq⟩
  · rw [eq, idle_eq] at ht
    obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := h.base_inv ht
    cases reply <;> exact ⟨replace _, rfl⟩
  · rw [eq] at ht
    obtain ⟨_, _, _, _, act, rfl⟩ := h.detach_inv ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := act.detach_inv
    exact ⟨replace _, rfl⟩

private theorem held {R} (e : σ.lk.val 0 = some (R, .held)) : ¬ Charged σ := by
  rintro ⟨_, f⟩
  rw [e] at f
  cases f

private theorem blank {R} (e : σ.lk.val 0 = some (R, .free (data (.num 0)))) : ¬ Charged σ := by
  rintro ⟨_, f⟩
  exact unequal (LockE.free.inj (Prod.mk.inj (Option.some.inj (e.symm.trans f))).2)

private theorem progress (h : system.move s b t) :
    t.2.1.pool = s.2.1.pool ∧ (b = true → Charged s.2.1 ∧ ¬ Charged t.2.1) ∧
      (Charged t.2.1 → Charged s.2.1) ∧ (s.2.2 = Phase.wait → b = true) := by
  cases h with
  | mk _ ev mv _ _ =>
    refine ⟨mv.pool_eq, ?_⟩
    cases ev.2.2 with
    | read =>
      obtain ⟨_, act, _, rfl⟩ := mv.node_inv
      cases act with
      | node _ a =>
        obtain ⟨c, _, _, _, _, e, _, _, rfl⟩ := a.acquire_inv
        refine ⟨fun _ => ⟨⟨_, e⟩, held (R := c.fml) ?_⟩, fun _ => ⟨_, e⟩, fun _ => rfl⟩
        exact FMap.val_insert_self _ _ _
    | clear =>
      rw [mv.quiet_inv.1]
      exact ⟨by simp, id, by simp⟩
    | unlock =>
      obtain ⟨_, act, _, rfl⟩ := mv.node_inv
      cases act with
      | node _ a =>
        obtain ⟨c, _, _, _, _, _, _, _, _, rfl⟩ := a.release_inv
        refine ⟨by simp, fun good => (blank (R := c.fml) ?_ good).elim, by simp⟩
        exact FMap.val_insert_self _ _ _

/-- Upper bound on releases still available to the actor. -/
private inductive Sends : Code → ℕ → Prop
  | entry n : Sends (run (.spend n)) n
  | write n : Sends (setOne (releaseN 0 (run (.spend n)))) (n + 1)
  | release n : Sends (releaseN 0 (run (.spend n))) (n + 1)

private def Reserve (σ : Config) (n : ℕ) :=
  ∃ i c k, Controls i σ c ∧ Sends c k ∧ k ≤ n ∧ (Charged σ → k < n)

private theorem next {g i B N} (h : Step (model ℕ).Mt (thr ℕ).sem σ g i B N ρ)
    (a : Reserve σ n) : Reserve ρ n := by
  obtain ⟨j, c, k, ctl, left, le, lt⟩ := a
  obtain ⟨⟨d, p⟩, ht⟩ := FMap.mem_dom_iff.mp h.mem_pool
  by_cases e : i = j
  swap
  · obtain ⟨ctl, lk⟩ := peer_turn h ctl e
    exact ⟨j, c, k, ctl, left, le, fun good => lt (by rwa [Charged, lk] at good)⟩
  subst j
  have eq := ((ctl _ _ _ ht).resolve_right fun bad => bad.1 rfl).2
  subst d
  cases left with
  | entry k =>
    cases k with
    | zero =>
      rw [idle_eq] at ht
      obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := h.base_inv ht
      cases reply <;> exact ⟨i, _, _, put ctl _ _, .entry 0, le, lt⟩
    | succ k =>
      rw [spend_eq] at ht
      obtain ⟨_, _, _, _, _, a, rfl⟩ := h.acquire_inv ht
      obtain ⟨cl, _, _, _, _, _, _, _, rfl⟩ := a.acquire_inv
      refine ⟨i, _, _, put (σ := σ.withTbl _) ctl _ _, .write _, le, fun good => ?_⟩
      exact (held (R := cl.fml) (FMap.val_insert_self _ _ _) good).elim
  | write k =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h.base_inv ht
    exact ⟨i, _, _, put ctl _ _, .release _, le, lt⟩
  | release k =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h.release_inv ht
    exact ⟨i, _, k, put (σ := σ.withTbl _) ctl _ _, .entry k, by omega, fun _ => by omega⟩

private theorem reserve_step (h : system.tr s t) (a : Reserve s.2.1 n) : Reserve t.2.1 n := by
  rcases h with ⟨_, st, _⟩ | ⟨_, mv⟩
  · exact next st a
  · obtain ⟨p, _, back, _⟩ := progress mv
    obtain ⟨j, c, k, ctl, left, le, lt⟩ := a
    exact ⟨j, c, k, fun i d r h => ctl i d r (p ▸ h), left, le, fun h => lt (back h)⟩

private theorem reserve_mark (h : system.move s true t) (a : Reserve s.2.1 n) :
    ∃ m < n, Reserve t.2.1 m := by
  obtain ⟨p, yes, _⟩ := progress h
  obtain ⟨ready, spent⟩ := yes rfl
  obtain ⟨j, c, k, ctl, left, _, lt⟩ := a
  exact ⟨k, lt ready, j, c, k, fun i d r h => ctl i d r (p ▸ h), left, le_rfl, fun h => (spent h).elim⟩

private theorem limit (path : Sys.MarkBudget.Can system k s) (a : Reserve s.2.1 n) : k ≤ n := by
  induction path generalizing n with
  | zero => exact Nat.zero_le _
  | pre e _ ih => exact ih (reserve_step e a)
  | more e _ ih =>
    obtain ⟨m, lt, hm⟩ := reserve_mark e a
    exact Nat.succ_le_of_lt ((ih hm).trans_lt lt)

private theorem alone (c : Code) : Controls 2 (Cfg.one table 2 c (share false) none) c := by
  intro i d p h
  change (FMap.single 2 _).val i = _ at h
  by_cases e : i = 2
  · subst i
    rw [FMap.val_single_self] at h
    exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  · rw [FMap.val_single_of_ne e] at h
    cases h

theorem cap {D : Finset ℕ} {n k : ℕ}
    (h : Sys.MarkBudget.Can system k (D, Cfg.one table 2 (run (.spend n)) (share false) none, .wait)) :
    k ≤ n :=
  limit h ⟨2, _, n, alone _, .entry n, le_rfl, fun a =>
    (blank (R := predicate) (FMap.val_insert_self _ _ _) a).elim⟩

private def Waiting (s : State) :=
  ∃ i n, (Controls i s.2.1 (run (.count n)) ∨ Controls i s.2.1 (run (.trial n))) ∧
    s.2.2 = .wait ∧ ¬ Charged s.2.1

private theorem no_move (a : Waiting s) (h : system.move s b t) : False := by
  obtain ⟨_, _, _, wait, no⟩ := a
  obtain ⟨_, yes, _, b⟩ := progress h
  exact no (yes (b wait)).1

theorem uncharged {D : Finset ℕ} (e : σ.toTbl = table) :
    ¬ system.move (D, σ, .wait) b t := by
  intro h
  obtain ⟨_, yes, _, wait⟩ := progress h
  have value : σ.lk.val 0 = some (predicate, .free (data (.num 0))) := by
    rw [e]
    exact FMap.val_insert_self _ _ _
  exact blank value (yes (wait rfl)).1

theorem disabled (D : Finset ℕ) (u : Stage) (b : Bool) (t : Finset ℕ × Config × Phase) :
    ¬ system.move (D, atStage u, .wait) b t := uncharged rfl

private theorem waiting_step {g i B N} (st : Step (model ℕ).Mt (thr ℕ).sem σ g i B N ρ)
    {q : Phase} {D V : Finset ℕ} (a : Waiting (D, σ, q)) :
    Waiting (V, ρ, q) ∨ ∃ n, Reserve ρ n := by
  obtain ⟨j, n, ctl, wait, no⟩ := a
  by_cases e : i = j
  swap
  · rcases ctl with count | trial
    · obtain ⟨h, lk⟩ := peer_turn st count e
      exact .inl ⟨j, n, .inl h, wait, fun good => no (by rwa [Charged, lk] at good)⟩
    · obtain ⟨h, lk⟩ := peer_turn st trial e
      exact .inl ⟨j, n, .inr h, wait, fun good => no (by rwa [Charged, lk] at good)⟩
  subst j
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  rcases ctl with chosen | trial
  · have eq := ((chosen _ _ _ ht).resolve_right fun bad => bad.1 rfl).2
    subst c
    rw [count_eq] at ht
    obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := st.base_inv ht
    cases reply
    · exact .inl ⟨i, n + 1, .inl (put chosen _ _), wait, no⟩
    · exact .inl ⟨i, n, .inr (put chosen _ _), wait, no⟩
  · have eq := ((trial _ _ _ ht).resolve_right fun bad => bad.1 rfl).2
    subst c
    rw [trial_eq] at ht
    obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := st.base_inv ht
    cases reply
    · exact .inr ⟨n, i, _, n, put trial _ _, .entry n, le_rfl, fun a => (no a).elim⟩
    · exact .inl ⟨i, 0, .inl (put trial _ _), wait, no⟩

private theorem transition (h : system.tr s t) (a : Waiting s) :
    Waiting t ∨ ∃ n, Reserve t.2.1 n := by
  rcases h with ⟨_, st, _⟩ | ⟨_, mv⟩
  · exact waiting_step st a
  · exact (no_move a mv).elim

open Sys.MarkBudget

private theorem tail_bound {s₀} (init : Waiting s₀) (r : system.Reach s₀ s) (mv : system.move s true t) :
    ∃ n, ∀ k, Can system k t → k ≤ n := by
  have inv : Waiting s ∨ ∃ n, Reserve s.2.1 n := by
    clear mv
    induction r with
    | refl => exact .inl init
    | tail _ e ih =>
      rcases ih with ok | ⟨n, ok⟩
      · exact transition e ok
      · exact .inr ⟨n, reserve_step e ok⟩
  rcases inv with a | ⟨_, a⟩
  · exact (no_move a mv).elim
  obtain ⟨n, _, ok⟩ := reserve_mark mv a
  exact ⟨n, fun _ h => limit h ok⟩

theorem after_mark {D : Finset ℕ} (r : system.Reach (D, initial, .wait) s) (mv : system.move s true t) :
    ∃ n, ∀ k, Can system k t → k ≤ n :=
  tail_bound ⟨2, 0, .inl (alone _), rfl, blank (R := predicate) (FMap.val_insert_self _ _ _)⟩ r mv

private theorem forbidden {v} (a : ∀ {s t}, system.Reach v s → system.move s true t →
    ∃ n, ∀ k, Can system k t → k ≤ n) : ¬ system.Inf v := by
  intro win
  obtain ⟨_, _, path, mark, more⟩ := win.unfold
  obtain ⟨n, maximum⟩ := a path mark
  obtain ⟨b, bound⟩ := bounded_of_inf more
  have many := many_iff.mpr (fun i => ⟨b, bound i⟩)
  exact Nat.not_succ_le_self n (maximum _ (many (n + 1)))

theorem no_infs (D : Finset ℕ) : ¬ system.Inf (D, initial, .wait) := forbidden after_mark

open Child

private theorem begins {D} (h : system.tr (D, entry (.count 0), .wait) t) : Waiting t := by
  rcases h with ⟨_, st, _⟩ | ⟨_, mv⟩
  swap
  · exact (uncharged (σ := entry (.count 0)) rfl mv).elim
  have acting := st.mem_pool
  change _ ∈ ({2} : Finset ℕ) at acting
  obtain rfl := Finset.mem_singleton.mp acting
  have atParent : (entry (.count 0)).pool.val 2 =
      some (launch (fun _ => run (.spend 0)) (run (.count 0)), share false) := by
    rw [entry, target, spawn]; exact FMap.val_single_self _ _
  obtain ⟨_, _, _, _, i, _, _, _, _, _, _, fresh, _, act, _, _, rfl⟩ := st.fork_inv atParent
  obtain ⟨_, _, rfl⟩ := act.fork_inv
  have ne : 2 ≠ i := by exact fun e => fresh (e ▸ Finset.mem_singleton_self _)
  refine ⟨i, 0, .inl ?_, rfl, blank (R := predicate) (FMap.val_insert_self _ _ _)⟩
  intro j c p ht
  change (((FMap.single 2 _).insert i _).insert 2 _).val j = _ at ht
  by_cases e : j = 2
  · subst j
    rw [FMap.val_insert_self] at ht
    exact .inr ⟨ne, .inr ⟨i, (Prod.mk.inj (Option.some.inj ht)).1.symm⟩⟩
  rw [FMap.val_insert_of_ne _ e] at ht
  by_cases g : j = i
  · subst j
    rw [FMap.val_insert_self] at ht
    exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj ht)).1.symm⟩
  rw [FMap.val_insert_of_ne _ g, FMap.val_single_of_ne e] at ht
  cases ht

theorem child_after_mark {D : Finset ℕ} (r : system.Reach (D, entry (.count 0), .wait) s)
    (mv : system.move s true t) : ∃ n, ∀ k, Can system k t → k ≤ n := by
  rcases Relation.ReflTransGen.cases_head r with rfl | ⟨_, first, rest⟩
  · exact (uncharged (σ := entry (.count 0)) rfl mv).elim
  · exact tail_bound (begins first) rest mv

theorem child_no_infs (D : Finset ℕ) : ¬ system.Inf (D, entry (.count 0), .wait) :=
  forbidden child_after_mark

theorem counting_no_infs (D : Finset ℕ) (live : Live σ (.count n)) (e : σ.toTbl = table) :
    ¬ system.Inf (D, σ, .wait) := by
  have init : Waiting (D, σ, .wait) := by
    have value : σ.lk.val 0 = some (predicate, .free (data (.num 0))) := by
      rw [e]
      exact FMap.val_insert_self _ _ _
    refine ⟨3, n, .inl ?_, rfl, blank value⟩
    intro j d p ht
    have mem : j ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    rw [live.2.2.2.2, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact .inr ⟨by decide, .inl (Prod.mk.inj (Option.some.inj (ht.symm.trans live.2.1))).1⟩
    · exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj (ht.symm.trans live.1))).1⟩
  exact forbidden (tail_bound init)

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
