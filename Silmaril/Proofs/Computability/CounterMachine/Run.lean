module

public import Silmaril.Computability.CounterMachine.Defs

public section

namespace Silmaril.Proofs.Computability.CounterMachine

open Silmaril.Computability.CounterMachine

variable {σ τ : Type} {step : σ → Option σ}

/-! ## The run algebra of a partial step function -/

theorem iterate_succ (n : Nat) (c : σ) :
    Dynamics.iterate step (n + 1) c = (step c).bind (Dynamics.iterate step n) := rfl

theorem iterate_add (i j : Nat) (c : σ) :
    Dynamics.iterate step (i + j) c
      = (Dynamics.iterate step i c).bind (Dynamics.iterate step j) := by
  induction i generalizing c with
  | zero => simp [Dynamics.iterate]
  | succ i ih =>
    rw [Nat.succ_add, iterate_succ, iterate_succ]
    cases step c <;> simp [ih]

theorem iterate_succ_last (n : Nat) (c : σ) :
    Dynamics.iterate step (n + 1) c = (Dynamics.iterate step n c).bind step := by
  have hOne (d : σ) : Dynamics.iterate step 1 d = step d := by
    rw [iterate_succ]
    cases step d <;> rfl
  simp only [iterate_add, hOne]

theorem iterate_none_of_le {i j : Nat} {c : σ}
    (hle : i ≤ j) (h : Dynamics.iterate step i c = none) :
    Dynamics.iterate step j c = none := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp [iterate_add, h]

/-- Past its first halt a run stays undefined: no later step count reaches a
configuration. -/
theorem iterate_eq_none_of_lt {c last : σ} {n j : Nat}
    (hStop : step last = none) (hRun : Dynamics.iterate step n c = some last) (hlt : n < j) :
    Dynamics.iterate step j c = none := by
  obtain ⟨u, rfl⟩ : ∃ u, j = n + (u + 1) := ⟨j - n - 1, by omega⟩
  rw [iterate_add, hRun]
  simp [iterate_succ, hStop]

theorem firstHalt_iff_first_none (c : σ) (n : Nat) :
    Dynamics.FirstHalt step c n ↔
      Dynamics.iterate step n c = none ∧ ∀ i < n, Dynamics.iterate step i c ≠ none := by
  cases n with
  | zero => simp [Dynamics.FirstHalt, Dynamics.iterate]
  | succ n =>
    constructor
    · rintro ⟨last, hRun, hStop⟩
      refine ⟨?_, fun i hi h => ?_⟩
      · simpa [iterate_succ_last, hRun] using hStop
      · have := iterate_none_of_le (step := step) (Nat.le_of_lt_succ hi) h
        simp [hRun] at this
    · rintro ⟨hStop, hEarlier⟩
      cases hRun : Dynamics.iterate step n c with
      | none => exact (hEarlier n (Nat.lt_succ_self n) hRun).elim
      | some last => exact ⟨last, hRun, by simpa [iterate_succ_last, hRun] using hStop⟩

theorem mem_haltTime_iff (c : σ) (n : Nat) :
    n ∈ Dynamics.haltTime step c ↔ Dynamics.FirstHalt step c n := by
  rw [Dynamics.haltTime, Nat.mem_rfind, firstHalt_iff_first_none]
  simp [PFun.lift, Option.isSome_iff_ne_none]

theorem firstHalt_unique {c : σ} {i j : Nat}
    (hi : Dynamics.FirstHalt step c i) (hj : Dynamics.FirstHalt step c j) : i = j :=
  Part.mem_unique ((mem_haltTime_iff c i).2 hi) ((mem_haltTime_iff c j).2 hj)

theorem haltTime_dom_iff (c : σ) :
    (Dynamics.haltTime step c).Dom ↔ ∃ n, Dynamics.FirstHalt step c n := by
  simp [Part.dom_iff_mem, mem_haltTime_iff]

/-- A deterministic run halts in at most one configuration. -/
theorem haltsWith_unique {c left right : σ}
    (hleft : Dynamics.HaltsWith step c left) (hright : Dynamics.HaltsWith step c right) :
    left = right := by
  obtain ⟨i, hi, hsi⟩ := hleft
  obtain ⟨j, hj, hsj⟩ := hright
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · rw [iterate_eq_none_of_lt hsi hi hlt] at hj
    exact absurd hj (by simp)
  · exact Option.some.inj (hi.symm.trans hj)
  · rw [iterate_eq_none_of_lt hsj hj hgt] at hi
    exact absurd hi (by simp)

theorem runFor_eq_halted_iff (fuel remaining : Nat) (c last : σ) :
    Dynamics.runFor step fuel c = .halted remaining last ↔
      ∃ n, n + remaining + 1 = fuel ∧ Dynamics.iterate step n c = some last
        ∧ step last = none := by
  induction fuel generalizing c with
  | zero => simp [Dynamics.runFor]
  | succ fuel ih =>
    cases h : step c with
    | none =>
      rw [Dynamics.runFor, h]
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
        | succ n => simp [iterate_succ, h] at hRun
    | some next =>
      rw [Dynamics.runFor, h, ih]
      constructor
      · rintro ⟨n, hFuel, hRun, hStop⟩
        exact ⟨n + 1, by omega, by simpa [iterate_succ, h] using hRun, hStop⟩
      · rintro ⟨n, hFuel, hRun, hStop⟩
        cases n with
        | zero =>
          have hLast : c = last := Option.some.inj hRun
          subst last
          simp [h] at hStop
        | succ n =>
          exact ⟨n, by omega, by simpa [iterate_succ, h] using hRun, hStop⟩

theorem runFor_eq_running_iff (fuel : Nat) (c next : σ) :
    Dynamics.runFor step fuel c = .running next ↔ Dynamics.iterate step fuel c = some next := by
  induction fuel generalizing c with
  | zero => simp [Dynamics.runFor, Dynamics.iterate]
  | succ fuel ih =>
    cases h : step c with
    | none => simp [Dynamics.runFor, iterate_succ, h]
    | some later => simp [Dynamics.runFor, iterate_succ, h, ih]

theorem haltWithin_eq_some_iff (fuel n : Nat) (c : σ) :
    Dynamics.haltWithin step fuel c = some n ↔ Dynamics.FirstHalt step c n ∧ n ≤ fuel := by
  constructor
  · unfold Dynamics.haltWithin
    split
    · simp
    · rename_i remaining last hResult
      intro hCount
      obtain ⟨i, hFuel, hRun, hStop⟩ := (runFor_eq_halted_iff fuel remaining c last).1 hResult
      have hTime : n = i + 1 := by
        have := Option.some.inj hCount
        omega
      subst n
      exact ⟨⟨last, hRun, hStop⟩, by omega⟩
  · rintro ⟨hHalt, hBound⟩
    cases n with
    | zero => exact hHalt.elim
    | succ n =>
      obtain ⟨last, hRun, hStop⟩ := hHalt
      have hResult := (runFor_eq_halted_iff fuel (fuel - (n + 1)) c last).2
        ⟨n, by omega, hRun, hStop⟩
      simp only [Dynamics.haltWithin, hResult, Option.some.injEq]
      omega

theorem haltWithin_eq_none_iff (fuel : Nat) (c : σ) :
    Dynamics.haltWithin step fuel c = none ↔ Dynamics.iterate step fuel c ≠ none := by
  unfold Dynamics.haltWithin
  cases hResult : Dynamics.runFor step fuel c with
  | running next =>
    simp [(runFor_eq_running_iff fuel c next).1 hResult]
  | halted remaining last =>
    obtain ⟨i, hFuel, hRun, hStop⟩ := (runFor_eq_halted_iff fuel remaining c last).1 hResult
    have hHalted : Dynamics.iterate step (i + 1) c = none := by
      simp [iterate_succ_last, hRun, hStop]
    have hFinal : Dynamics.iterate step fuel c = none :=
      iterate_none_of_le (by omega) hHalted
    simp [hFinal]

/-! ## Simulation transfer

A map on configurations that commutes with the step functions transports every run
notion. The two-counter bridge of `Silmaril.Computability.CounterMachine.Two` is an
instance. -/

variable {source : σ → Option σ} {target : τ → Option τ} {embed : σ → τ}

theorem step_none_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) :
    target (embed c) = none ↔ source c = none := by
  rw [h c]
  cases source c <;> simp

theorem iterate_map (h : ∀ c, target (embed c) = (source c).map embed) (n : Nat) (c : σ) :
    Dynamics.iterate target n (embed c) = (Dynamics.iterate source n c).map embed := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ, iterate_succ, h c]
    cases source c <;> simp [ih]

theorem iterate_none_map (h : ∀ c, target (embed c) = (source c).map embed) (n : Nat) (c : σ) :
    Dynamics.iterate target n (embed c) = none ↔ Dynamics.iterate source n c = none := by
  rw [iterate_map h]
  cases Dynamics.iterate source n c <;> simp

theorem runFor_map (h : ∀ c, target (embed c) = (source c).map embed) (fuel : Nat) (c : σ) :
    Dynamics.runFor target fuel (embed c)
      = (Dynamics.runFor source fuel c).map embed := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    cases hc : source c with
    | none => simp [Dynamics.runFor, h c, hc, Dynamics.Result.map]
    | some next => simp [Dynamics.runFor, h c, hc, ih]

theorem firstHalt_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) (n : Nat) :
    Dynamics.FirstHalt target (embed c) n ↔ Dynamics.FirstHalt source c n := by
  rw [firstHalt_iff_first_none, firstHalt_iff_first_none]
  constructor
  · rintro ⟨hStop, hEarlier⟩
    exact ⟨(iterate_none_map h n c).1 hStop,
      fun i hi hNone => hEarlier i hi ((iterate_none_map h i c).2 hNone)⟩
  · rintro ⟨hStop, hEarlier⟩
    exact ⟨(iterate_none_map h n c).2 hStop,
      fun i hi hNone => hEarlier i hi ((iterate_none_map h i c).1 hNone)⟩

theorem haltWithin_map (h : ∀ c, target (embed c) = (source c).map embed) (fuel : Nat) (c : σ) :
    Dynamics.haltWithin target fuel (embed c) = Dynamics.haltWithin source fuel c := by
  cases hResult : Dynamics.runFor source fuel c with
  | running next => simp [Dynamics.haltWithin, runFor_map h, hResult, Dynamics.Result.map]
  | halted remaining last => simp [Dynamics.haltWithin, runFor_map h, hResult, Dynamics.Result.map]

theorem haltTime_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) :
    Dynamics.haltTime target (embed c) = Dynamics.haltTime source c := by
  apply Part.ext
  intro n
  rw [mem_haltTime_iff, mem_haltTime_iff, firstHalt_map h]

theorem haltsWith_map (h : ∀ c, target (embed c) = (source c).map embed)
    (hembed : Function.Injective embed) (c last : σ) :
    Dynamics.HaltsWith target (embed c) (embed last) ↔ Dynamics.HaltsWith source c last := by
  constructor
  · rintro ⟨n, hRun, hStop⟩
    rw [iterate_map h] at hRun
    refine ⟨n, ?_, (step_none_map h last).1 hStop⟩
    cases hd : Dynamics.iterate source n c with
    | none => rw [hd] at hRun; simp at hRun
    | some d =>
      have hImage : embed d = embed last := by
        rw [hd] at hRun
        simpa using hRun
      rw [hembed hImage]
  · rintro ⟨n, hRun, hStop⟩
    exact ⟨n, by rw [iterate_map h, hRun]; rfl, (step_none_map h last).2 hStop⟩

end Silmaril.Proofs.Computability.CounterMachine
