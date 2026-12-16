module

public import Silmaril.SSA.AlgebraicSimulation.Defs

public section
namespace Silmaril.Proofs.SSA.AlgebraicSimulation
open Silmaril.SSA.AlgebraicSimulation

variable {A B O E L : Type} {d : Machine A E O} {e : Machine B E O}
  {R : A → B → Prop} {rank : A → Nat} {s : State A E O} {t : State B E O}

theorem advance_add (d : Machine A E O) (m n : Nat) (s : State A E O) :
    d.advance (m + n) s = d.advance n (d.advance m s) := by
  induction m generalizing s with
  | zero => simp [Machine.advance]
  | succ m ih => rw [Nat.succ_add, Machine.advance, ih]; rfl

private theorem stays (d : Machine A E O) (n : Nat) (z : O × List E) :
    d.advance n (.inr z) = .inr z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem persists (q : Observation E O) (h : q.at s) : q.at (d.tick s) := by
  cases q with
  | exit z => change s = .inr z at h; subst s; rfl
  | events es =>
    cases s with
    | inr z => exact h
    | inl p =>
      rcases p with ⟨a, log⟩
      rcases hn : d.next a with ⟨events, dest⟩
      have ext : es <+: log ++ events := List.IsPrefix.trans h ⟨events, rfl⟩
      cases dest <;> simpa [Machine.tick, hn, Observation.at, trace] using ext

private theorem later (q : Observation E O) {n k : Nat} (le : n ≤ k)
    (h : q.at (d.advance n s)) : q.at (d.advance k s) := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [advance_add]; exact persists q ih

private theorem agrees (h : Related R s t) (q : Observation E O) : q.at s ↔ q.at t := by
  rcases s with ⟨a, es⟩ | z <;> rcases t with ⟨b, fs⟩ | y
  · cases h.2; cases q <;> simp [Observation.at, trace]
  · exact h.elim
  · exact h.elim
  · change z = y at h; subst y; cases q <;> simp [Observation.at, trace]

private theorem match_tick (c : Certificate d e R rank) (h : Related R s t) :
    ∃ k, Related R (d.tick s) (e.advance k t) ∧
      (0 < k ∨ height rank (d.tick s) < height rank s) := by
  rcases s with ⟨a, es⟩ | z <;> rcases t with ⟨b, fs⟩ | y
  · cases h.2; exact c a b h.1 es
  · exact h.elim
  · exact h.elim
  · exact ⟨1, h, Or.inl Nat.zero_lt_one⟩

theorem align_source (c : Certificate d e R rank) (h : Related R s t) (n : Nat) :
    ∃ k, Related R (d.advance n s) (e.advance k t) := by
  induction n generalizing s t with
  | zero => exact ⟨0, h⟩
  | succ n ih =>
    obtain ⟨k, next, _⟩ := match_tick c h
    obtain ⟨m, rest⟩ := ih next
    exact ⟨k + m, by rw [advance_add e]; exact rest⟩

/-- On a zero match only the rank decreases. A positive match either
covers the requested budget or reduces the remaining budget. -/
theorem align_target {s : State A E O} {t : State B E O}
    (c : Certificate d e R rank) (h : Related R s t) (n : Nat) :
    ∃ m k, n ≤ k ∧ Related R (d.advance m s) (e.advance k t) := by
  obtain ⟨k, next, progress⟩ := match_tick c h
  by_cases enough : n ≤ k
  · exact ⟨1, k, enough, next⟩
  · obtain ⟨m, j, bound, rest⟩ := align_target c next (n - k)
    exact ⟨m + 1, k + j, by omega, by rw [advance_add e]; exact rest⟩
termination_by (n, height rank s)
decreasing_by
  by_cases hk : k = 0
  · subst k; apply Prod.Lex.right; omega
  · apply Prod.Lex.left; omega

theorem lift (c : Certificate d e R rank) (h : Related R s t) : Simulates d e s t := by
  intro q
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := align_source c h n
    exact ⟨k, (agrees hk q).mp hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, k, le, hk⟩ := align_target c h n
    exact ⟨m, (agrees hk q).mpr (later q le hn)⟩

theorem run_iff (d : Machine A E O) (label : A → L) (n : Nat)
    (p : A × List E) (z : O × List E) :
    (d.driver label).run n p = some z ↔ d.advance n (.inl p) = .inr z := by
  induction n generalizing p with
  | zero => simp [SSA.ControlFlow.Driver.run, Machine.advance]
  | succ n ih =>
    rw [SSA.ControlFlow.Driver.run, Machine.advance]
    cases ht : d.tick (.inl p) with
    | inl p' => simpa [Machine.driver, ht] using ih p'
    | inr y => simp [Machine.driver, ht, stays]

open Silmaril.Semantics.Region Silmaril.SSA.ControlFlow

theorem exit_iff (d : Machine A E O) (label : A → L)
    (p : A × List E) (z : O × List E) :
    FirstExit (d.driver label).system Driver.internal (.inl p) [] (.inr z) ↔
      d.observes (.inl p) (.exit z) := by
  rw [Driver.exit_iff]
  constructor
  · rintro ⟨y, n, eq, _, hn⟩
    cases Sum.inr.inj eq
    exact ⟨n, (run_iff d label n p z).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨z, n, rfl, rfl, (run_iff d label n p z).mpr hn⟩

theorem finishes_iff (d : Machine A E O) (label : A → L) (p : A × List E) :
    Finishes (d.driver label).system Driver.internal (.inl p) ↔
      ∃ z, d.observes (.inl p) (.exit z) := by
  rw [Driver.finishes_iff]
  constructor
  · rintro ⟨n, z, hn⟩; exact ⟨z, n, (run_iff d label n p z).mp hn⟩
  · rintro ⟨z, n, hn⟩; exact ⟨n, z, (run_iff d label n p z).mpr hn⟩

theorem diverges_iff (d : Machine A E O) (label : A → L) (p : A × List E) :
    Diverges (d.driver label).system Driver.internal (.inl p) ↔
      ¬ Finishes (d.driver label).system Driver.internal (.inl p) := by
  rw [Driver.diverges_iff _ (fun _ => rfl), Driver.finishes_iff]
  constructor
  · rintro h ⟨n, z, hn⟩; rw [h n] at hn; cases hn
  · intro h n
    cases hn : (d.driver label).run n p with
    | none => rfl
    | some z => exact (h ⟨n, z, hn⟩).elim

theorem observes_of_exit {z : O × List E} (h : d.observes s (.exit z)) (q : Observation E O) :
    d.observes s q ↔ q.at (.inr z : State A E O) := by
  obtain ⟨n, hn⟩ := h
  change d.advance n s = .inr z at hn
  constructor
  · rintro ⟨m, hm⟩
    have hq := later q (Nat.le_add_left m n) hm
    rwa [advance_add, hn, stays] at hq
  · intro hq; exact ⟨n, hn.symm ▸ hq⟩

theorem of_exit {z : O × List E} (h : d.observes s (.exit z))
    (j : e.observes t (.exit z)) : Simulates d e s t := by
  intro q
  rw [observes_of_exit h, observes_of_exit j]
  cases q <;> simp [Observation.at, trace]

end Silmaril.Proofs.SSA.AlgebraicSimulation
