module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts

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

private def Solo (σ : Config) (c : Code) :=
  ∀ t d p, σ.pool.val t = some (d, p) → t = 2 ∧ d = c

private def Charged (σ : Config) := ∃ R, σ.lk.val 0 = some (R, .free (data (.num 1)))

variable {σ ρ : Config} {u : (thr ℕ).Tr Unit} {n k : ℕ} {s t : Finset ℕ × Config × Phase} {b : Bool}

private theorem put (solo : Solo σ u) (c : Code) (p : Owned) : Solo (σ.setThr 2 c p) c := by
  intro i d q h
  change (σ.pool.insert 2 _).val i = _ at h
  by_cases e : i = 2
  · subst i
    rw [FMap.val_insert_self] at h
    exact ⟨rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  · rw [FMap.val_insert_of_ne _ e] at h
    exact (e (solo _ _ _ h).1).elim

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
  ∃ c k, Solo σ c ∧ Sends c k ∧ k ≤ n ∧ (Charged σ → k < n)

private theorem next {g i B N} (h : Step (model ℕ).Mt (thr ℕ).sem σ g i B N ρ)
    (a : Reserve σ n) : Reserve ρ n := by
  obtain ⟨c, k, solo, left, le, lt⟩ := a
  obtain ⟨⟨d, p⟩, ht⟩ := FMap.mem_dom_iff.mp h.mem_pool
  obtain ⟨rfl, eq⟩ := solo _ _ _ ht
  subst d
  cases left with
  | entry k =>
    cases k with
    | zero =>
      rw [idle_eq] at ht
      obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := h.base_inv ht
      cases reply <;> exact ⟨_, _, put solo _ _, .entry 0, le, lt⟩
    | succ k =>
      rw [spend_eq] at ht
      obtain ⟨_, _, _, _, _, a, rfl⟩ := h.acquire_inv ht
      obtain ⟨cl, _, _, _, _, _, _, _, rfl⟩ := a.acquire_inv
      refine ⟨_, _, put (σ := σ.withTbl _) solo _ _, .write _, le, fun good => ?_⟩
      exact (held (R := cl.fml) (FMap.val_insert_self _ _ _) good).elim
  | write k =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h.base_inv ht
    exact ⟨_, _, put solo _ _, .release _, le, lt⟩
  | release k =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h.release_inv ht
    exact ⟨_, k, put (σ := σ.withTbl _) solo _ _, .entry k, by omega, fun _ => by omega⟩

private theorem reserve_step (h : system.tr s t) (a : Reserve s.2.1 n) : Reserve t.2.1 n := by
  rcases h with ⟨_, st, _⟩ | ⟨_, mv⟩
  · exact next st a
  · obtain ⟨p, _, back, _⟩ := progress mv
    obtain ⟨c, k, solo, left, le, lt⟩ := a
    exact ⟨c, k, fun i d r h => solo i d r (p ▸ h), left, le, fun h => lt (back h)⟩

private theorem reserve_mark (h : system.move s true t) (a : Reserve s.2.1 n) :
    ∃ m < n, Reserve t.2.1 m := by
  obtain ⟨p, yes, _⟩ := progress h
  obtain ⟨ready, spent⟩ := yes rfl
  obtain ⟨c, k, solo, left, _, lt⟩ := a
  exact ⟨k, lt ready, c, k, fun i d r h => solo i d r (p ▸ h), left, le_rfl, fun h => (spent h).elim⟩

private theorem limit (path : Sys.MarkBudget.Can system k s) (a : Reserve s.2.1 n) : k ≤ n := by
  induction path generalizing n with
  | zero => exact Nat.zero_le _
  | pre e _ ih => exact ih (reserve_step e a)
  | more e _ ih =>
    obtain ⟨m, lt, hm⟩ := reserve_mark e a
    exact Nat.succ_le_of_lt ((ih hm).trans_lt lt)

private theorem alone (c : Code) : Solo (Cfg.one table 2 c (share false) none) c := by
  intro i d p h
  change (FMap.single 2 _).val i = _ at h
  by_cases e : i = 2
  · subst i
    rw [FMap.val_single_self] at h
    exact ⟨rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  · rw [FMap.val_single_of_ne e] at h
    cases h

theorem cap {D : Finset ℕ} {n k : ℕ}
    (h : Sys.MarkBudget.Can system k (D, Cfg.one table 2 (run (.spend n)) (share false) none, .wait)) :
    k ≤ n :=
  limit h ⟨_, n, alone _, .entry n, le_rfl, fun a =>
    (blank (R := predicate) (FMap.val_insert_self _ _ _) a).elim⟩

private def Waiting (s : State) :=
  ∃ n, (Solo s.2.1 (run (.count n)) ∨ Solo s.2.1 (run (.trial n))) ∧ s.2.2 = .wait ∧ ¬ Charged s.2.1

private theorem no_move (a : Waiting s) (h : system.move s b t) : False := by
  obtain ⟨_, _, wait, no⟩ := a
  obtain ⟨_, yes, _, b⟩ := progress h
  exact no (yes (b wait)).1

theorem disabled (D : Finset ℕ) (u : Stage) (b : Bool) (t : Finset ℕ × Config × Phase) :
    ¬ system.move (D, atStage u, .wait) b t := by
  intro h
  obtain ⟨_, yes, _, wait⟩ := progress h
  exact blank (R := predicate) (FMap.val_insert_self _ _ _) (yes (wait rfl)).1

private theorem transition (h : system.tr s t) (a : Waiting s) :
    Waiting t ∨ ∃ n, Reserve t.2.1 n := by
  rcases h with ⟨_, st, _⟩ | ⟨_, mv⟩
  swap
  · exact (no_move a mv).elim
  obtain ⟨n, solo, wait, no⟩ := a
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  rcases solo with chosen | trial
  · obtain ⟨rfl, eq⟩ := chosen _ _ _ ht
    subst c
    rw [count_eq] at ht
    obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := st.base_inv ht
    cases reply
    · exact .inl ⟨n + 1, .inl (put chosen _ _), wait, no⟩
    · exact .inl ⟨n, .inr (put chosen _ _), wait, no⟩
  · obtain ⟨rfl, eq⟩ := trial _ _ _ ht
    subst c
    rw [trial_eq] at ht
    obtain ⟨_, _, reply, _, _, _, _, _, _, _, rfl⟩ := st.base_inv ht
    cases reply
    · exact .inr ⟨n, _, n, put trial _ _, .entry n, le_rfl, fun a => (no a).elim⟩
    · exact .inl ⟨0, .inl (put trial _ _), wait, no⟩

open Sys.MarkBudget

theorem after_mark {D : Finset ℕ} (r : system.Reach (D, initial, .wait) s) (mv : system.move s true t) :
    ∃ n, ∀ k, Can system k t → k ≤ n := by
  have inv : Waiting s ∨ ∃ n, Reserve s.2.1 n := by
    clear mv
    induction r with
    | refl => exact .inl ⟨0, .inl (alone _), rfl, blank (R := predicate) (FMap.val_insert_self _ _ _)⟩
    | tail _ e ih =>
      rcases ih with ok | ⟨n, ok⟩
      · exact transition e ok
      · exact .inr ⟨n, reserve_step e ok⟩
  rcases inv with a | ⟨_, a⟩
  · exact (no_move a mv).elim
  obtain ⟨n, _, ok⟩ := reserve_mark mv a
  exact ⟨n, fun _ h => limit h ok⟩

theorem no_infs (D : Finset ℕ) : ¬ system.Inf (D, initial, .wait) := by
  intro win
  obtain ⟨_, _, path, mark, more⟩ := win.unfold
  obtain ⟨n, maximum⟩ := after_mark path mark
  obtain ⟨b, bound⟩ := bounded_of_inf more
  have many := many_iff.mpr (fun i => ⟨b, bound i⟩)
  exact Nat.not_succ_le_self n (maximum _ (many (n + 1)))

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
