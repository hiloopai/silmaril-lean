module

public import Silmaril.Proofs.Computability.CounterMachine.Run

public section

namespace Silmaril.Proofs.Computability.CounterMachine

open Silmaril.Computability.CounterMachine

variable {Q : Type} {k : Nat} {m : Machine Q k}

/-! ## How one instruction moves the counters -/

/-- A step leaves the counters alone, or changes the counter its instruction names by
one. In particular no instruction touches two counters. -/
theorem step_counters {c next : Config Q k} (h : m.step c = some next) :
    next.counters = c.counters
      ∨ ∃ r, (m.transition c.state).counter = some r
        ∧ (next.counters = Function.update c.counters r (c.counters r + 1)
          ∨ ∃ v, c.counters r = v + 1 ∧ next.counters = Function.update c.counters r v) := by
  cases hi : m.transition c.state with
  | inc r target =>
    have hstep : m.step c = some ⟨target, Function.update c.counters r (c.counters r + 1)⟩ := by
      simp [Machine.step, hi]
    obtain rfl := Option.some.inj (hstep.symm.trans h)
    exact Or.inr ⟨r, by simp [Instruction.counter], Or.inl rfl⟩
  | decOrJump r positive zero =>
    cases hv : c.counters r with
    | zero =>
      have hstep : m.step c = some ⟨zero, c.counters⟩ := by simp [Machine.step, hi, hv]
      obtain rfl := Option.some.inj (hstep.symm.trans h)
      exact Or.inl rfl
    | succ v =>
      have hstep : m.step c = some ⟨positive, Function.update c.counters r v⟩ := by
        simp [Machine.step, hi, hv]
      obtain rfl := Option.some.inj (hstep.symm.trans h)
      exact Or.inr ⟨r, by simp [Instruction.counter], Or.inr ⟨v, hv, rfl⟩⟩
  | halt =>
    have hstep : m.step c = none := by simp [Machine.step, hi]
    rw [hstep] at h
    exact absurd h (by simp)

/-- A counter the current instruction does not name survives the step. -/
theorem step_counters_of_ne {c next : Config Q k} {r : Fin k} (h : m.step c = some next)
    (hne : (m.transition c.state).counter ≠ some r) : next.counters r = c.counters r := by
  rcases step_counters h with hsame | ⟨written, hwritten, hcase⟩
  · rw [hsame]
  · have hother : r ≠ written := fun hEq => hne (by rw [hwritten, hEq])
    rcases hcase with hinc | ⟨v, _, hdec⟩
    · rw [hinc, Function.update_of_ne hother]
    · rw [hdec, Function.update_of_ne hother]

/-- One instruction adds at most one to a counter. -/
theorem step_counters_le {c next : Config Q k} (h : m.step c = some next) (r : Fin k) :
    next.counters r ≤ c.counters r + 1 := by
  rcases step_counters h with hsame | ⟨written, _, hcase⟩
  · rw [hsame]
    omega
  · rcases hcase with hinc | ⟨v, hv, hdec⟩
    · by_cases hr : r = written
      · subst hr
        rw [hinc, Function.update_self]
      · rw [hinc, Function.update_of_ne hr]
        omega
    · by_cases hr : r = written
      · subst hr
        rw [hdec, Function.update_self]
        omega
      · rw [hdec, Function.update_of_ne hr]
        omega

theorem runFrom_succ (n : Nat) (c : Config Q k) :
    m.runFrom (n + 1) c = (m.step c).bind (m.runFrom n) := rfl

/-- A time bound is a space bound: `n` instructions add at most `n` to any counter. This
is the standard reason a counter machine's reachable configurations are finite once both
its step count and its input are bounded. -/
theorem runFrom_counters_le {c last : Config Q k} {n : Nat}
    (h : m.runFrom n c = some last) (r : Fin k) : last.counters r ≤ c.counters r + n := by
  induction n generalizing c with
  | zero =>
    obtain rfl := Option.some.inj h
    omega
  | succ n ih =>
    rw [runFrom_succ] at h
    cases hs : m.step c with
    | none =>
      rw [hs] at h
      exact absurd h (by simp)
    | some next =>
      rw [hs] at h
      have hrest : m.runFrom n next = some last := h
      have hstep := step_counters_le hs r
      have := ih hrest
      omega

/-! ## The executable evaluator against the relational specification -/

theorem computes_of_evalWithin {fuel : Nat} {i : Fin k} {input : Fin k → Nat} {value : Nat}
    (h : m.evalWithin fuel i input = some value) : m.Computes i input value := by
  unfold Machine.evalWithin at h
  cases hResult : m.runFor fuel (m.initial input) with
  | running next =>
    rw [hResult] at h
    exact absurd h (by simp)
  | halted remaining last =>
    rw [hResult] at h
    obtain ⟨n, _, hRun, hStop⟩ :=
      (runFor_eq_halted_iff fuel remaining (m.initial input) last).1 hResult
    exact ⟨last, ⟨n, hRun, hStop⟩, Option.some.inj h⟩

/-- The relational specification is exactly what the executable evaluator finds, given
enough fuel. -/
theorem computes_iff_evalWithin {i : Fin k} {input : Fin k → Nat} {value : Nat} :
    m.Computes i input value ↔ ∃ fuel, m.evalWithin fuel i input = some value := by
  constructor
  · rintro ⟨last, ⟨n, hRun, hStop⟩, hValue⟩
    refine ⟨n + 1, ?_⟩
    have hResult : m.runFor (n + 1) (m.initial input) = .halted 0 last :=
      (runFor_eq_halted_iff (n + 1) 0 (m.initial input) last).2 ⟨n, by omega, hRun, hStop⟩
    simp [Machine.evalWithin, hResult, hValue]
  · rintro ⟨fuel, h⟩
    exact computes_of_evalWithin h

/-! ## Determinism -/

/-- The halting configuration of a run is unique, so `Machine.Computes` is
single-valued. -/
theorem computes_unique {i : Fin k} {input : Fin k → Nat} {left right : Nat}
    (hleft : m.Computes i input left) (hright : m.Computes i input right) : left = right := by
  obtain ⟨lastLeft, hRunLeft, hValueLeft⟩ := hleft
  obtain ⟨lastRight, hRunRight, hValueRight⟩ := hright
  obtain rfl := haltsWith_unique hRunLeft hRunRight
  rw [← hValueLeft, ← hValueRight]

end Silmaril.Proofs.Computability.CounterMachine
