module

public import Silmaril.Computability.BusyBeaver.Defs

public section

namespace Silmaril.Computability.BusyBeaver.Proofs

variable {Q Γ : Type} [Inhabited Γ] (m : Machine Q Γ)

theorem runFrom_succ (n : Nat) (c : Config Q Γ) :
    m.runFrom (n + 1) c = (m.step c).bind (m.runFrom n) := by
  cases h : m.step c <;> simp [Machine.runFrom, Machine.runFor, h]

theorem runFrom_add (i j : Nat) (c : Config Q Γ) :
    m.runFrom (i + j) c = (m.runFrom i c).bind (m.runFrom j) := by
  induction i generalizing c with
  | zero => simp [Machine.runFrom, Machine.runFor]
  | succ i ih =>
    simp only [Nat.succ_add, runFrom_succ]
    cases m.step c <;> simp [ih]

theorem runFrom_succ_last (n : Nat) (c : Config Q Γ) :
    m.runFrom (n + 1) c = (m.runFrom n c).bind m.step := by
  have hOne (d : Config Q Γ) : m.runFrom 1 d = m.step d := by
    rw [runFrom_succ]
    cases m.step d <;> rfl
  simp only [runFrom_add, hOne]

theorem runFrom_none_of_le {i j : Nat} {c : Config Q Γ}
    (hle : i ≤ j) (h : m.runFrom i c = none) : m.runFrom j c = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp [runFrom_add, h]

theorem firstHaltFrom_iff_first_none (c : Config Q Γ) (n : Nat) :
    m.FirstHaltFrom c n ↔ m.runFrom n c = none ∧ ∀ k < n, m.runFrom k c ≠ none := by
  cases n with
  | zero => simp [Machine.FirstHaltFrom, Machine.runFrom, Machine.runFor]
  | succ n =>
    constructor
    · rintro ⟨last, hRun, hStop⟩
      refine ⟨?_, fun k hk h => ?_⟩
      · simpa [runFrom_succ_last, hRun] using hStop
      · have := runFrom_none_of_le m (Nat.le_of_lt_succ hk) h
        simp [hRun] at this
    · rintro ⟨hStop, hEarlier⟩
      cases hRun : m.runFrom n c with
      | none => exact (hEarlier n (Nat.lt_succ_self n) hRun).elim
      | some last => exact ⟨last, hRun, by simpa [runFrom_succ_last, hRun] using hStop⟩

theorem mem_haltTimeFrom_iff (c : Config Q Γ) (n : Nat) :
    n ∈ m.haltTimeFrom c ↔ m.FirstHaltFrom c n := by
  rw [Machine.haltTimeFrom, Nat.mem_rfind, firstHaltFrom_iff_first_none]
  simp [PFun.lift, Option.isSome_iff_ne_none]

theorem runFor_eq_halted_iff (fuel remaining : Nat) (c last : Config Q Γ) :
    m.runFor fuel c = .halted remaining last ↔
      ∃ n, n + remaining + 1 = fuel ∧ m.runFrom n c = some last ∧ m.step last = none := by
  induction fuel generalizing c with
  | zero => simp [Machine.runFor]
  | succ fuel ih =>
    cases h : m.step c with
    | none =>
      rw [Machine.runFor, h]
      constructor
      · intro hResult
        cases hResult
        exact ⟨0, by omega, rfl, h⟩
      · rintro ⟨n, hFuel, hRun, _⟩
        cases n with
        | zero =>
          have hLast : c = last := Option.some.inj hRun
          have hRemaining : remaining = fuel := by omega
          subst last remaining
          rfl
        | succ n => simp [runFrom_succ, h] at hRun
    | some next =>
      rw [Machine.runFor, h, ih]
      constructor
      · rintro ⟨n, hFuel, hRun, hStop⟩
        exact ⟨n + 1, by omega, by simpa [runFrom_succ, h] using hRun, hStop⟩
      · rintro ⟨n, hFuel, hRun, hStop⟩
        cases n with
        | zero =>
          have hLast : c = last := Option.some.inj hRun
          subst last
          simp [h] at hStop
        | succ n =>
          exact ⟨n, by omega, by simpa [runFrom_succ, h] using hRun, hStop⟩

theorem haltWithinFrom_eq_some_iff (fuel n : Nat) (c : Config Q Γ) :
    m.haltWithinFrom fuel c = some n ↔ m.FirstHaltFrom c n ∧ n ≤ fuel := by
  constructor
  · unfold Machine.haltWithinFrom
    split
    · simp
    · rename_i remaining last hResult
      intro hCount
      obtain ⟨k, hFuel, hRun, hStop⟩ := (runFor_eq_halted_iff m fuel remaining c last).1 hResult
      have hTime : n = k + 1 := by
        have := Option.some.inj hCount
        omega
      subst n
      exact ⟨⟨last, hRun, hStop⟩, by omega⟩
  · rintro ⟨hHalt, hBound⟩
    cases n with
    | zero => exact hHalt.elim
    | succ n =>
      obtain ⟨last, hRun, hStop⟩ := hHalt
      have hResult := (runFor_eq_halted_iff m fuel (fuel - (n + 1)) c last).2
        ⟨n, by omega, hRun, hStop⟩
      simp only [Machine.haltWithinFrom, hResult, Option.some.injEq]
      omega

end Silmaril.Computability.BusyBeaver.Proofs
