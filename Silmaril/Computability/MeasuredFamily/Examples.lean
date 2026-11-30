module

import Silmaril.Computability.MeasuredFamily.Thms
import Silmaril.Computability.MeasuredFamily.StepMachine.Thms

namespace Silmaril.Computability.MeasuredFamily

private def countdown : StepMachine (Option Nat) (Option Nat) where
  initial := id
  step
    | none => some none
    | some 0 => none
    | some (n + 1) => some (some n)

private def family : MeasuredFamily (Option Nat × Bool) (Option Nat) where
  program := Prod.fst
  truth x := x.1.isSome
  size x := x.1.getD 0

private theorem firstHalt_countdown (n : Nat) : countdown.haltCost.FirstHalt (some n) n := by
  induction n with
  | zero => exact ⟨some 0, .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨final, path, halted⟩ := ih
    exact ⟨final, .cons (show countdown.step (some (n + 1)) = some (some n) from rfl) path, halted⟩

private theorem noHalt_loop (fuel : Nat) : countdown.firstHaltWithin? none fuel = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp [StepMachine.firstHaltWithin?, show countdown.step none = some none from rfl, ih]

private theorem recognizes : family.Recognizes countdown.haltCost := by
  intro x
  rcases x with ⟨p, tag⟩
  cases p with
  | none =>
    constructor
    · rintro ⟨steps, first⟩
      have found := countdown.firstHaltWithin?_eq_some.mpr ⟨first, Nat.le_refl steps⟩
      change countdown.firstHaltWithin? none steps = some steps at found
      rw [noHalt_loop] at found
      contradiction
    · intro impossible
      contradiction
  | some n => exact ⟨fun _ => rfl, fun _ => ⟨n, firstHalt_countdown n⟩⟩

private def linear : PolynomialClock := ⟨1, by decide, 1⟩

private theorem linear_bound : family.BoundedBy countdown.haltCost linear.budget := by
  rintro ⟨p, tag⟩ truth
  cases p with
  | none => contradiction
  | some n => exact ⟨n, firstHalt_countdown n, by simp [family, linear, PolynomialClock.budget]⟩

example : family.PolynomiallyBounded countdown.haltCost := ⟨linear, linear_bound⟩

example (x : Option Nat × Bool) :
    family.clocked countdown.simulator linear.budget x = true ↔ family.truth x :=
  (clocked_correct_iff countdown.simulator recognizes).mpr linear_bound x

example : family.clocked countdown.simulator (fun _ => 0) (some 0, true) = true := rfl
example : family.clocked countdown.simulator (fun _ => 4) (some 4, true) = true := rfl
example : family.clocked countdown.simulator (fun _ => 3) (some 4, true) = false := rfl
example : family.clocked countdown.simulator linear.budget (none, true) = false := rfl

example : linear.exponentialBudget 2 = 8 := rfl

example : ∃ exponent : PolynomialClock, ∀ x,
    family.clocked countdown.simulator exponent.exponentialBudget x = true ↔ family.truth x :=
  (exponentiallyBounded_iff_exists_clocked_correct countdown.simulator recognizes).mp
    (PolynomiallyBounded.exponentiallyBounded ⟨linear, linear_bound⟩)

-- Every positive size still occurs, but the size-zero fiber now contains
-- countdowns of every length.
private def collapsed : MeasuredFamily (Option Nat × Bool) (Option Nat) :=
  { family with size := fun x => if x.2 then family.size x else 0 }

example : collapsed.EventuallyBigO countdown.haltCost (fun n => n + 1) := by
  refine ⟨1, by decide, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  rintro n positive ⟨p, tag⟩ size truth
  cases tag with
  | false =>
    have zero : 0 = n := size
    rw [← zero] at positive
    exact False.elim (Nat.not_succ_le_zero 0 positive)
  | true =>
    have actual : family.size (p, true) = n := size
    simpa [collapsed, linear, PolynomialClock.budget, actual] using linear_bound (p, true) truth

example : ¬ collapsed.GlobalBigO countdown.haltCost (fun n => n + 1) := by
  intro global
  obtain ⟨B, small⟩ := (globalBigO_iff.mp global).2.1 1
  obtain ⟨steps, first, within⟩ := small (some (B + 1), false) (Nat.zero_lt_succ 0) rfl
  have eq : steps = B + 1 := countdown.haltCost.unique first (firstHalt_countdown (B + 1))
  rw [eq] at within
  exact Nat.not_succ_le_self B within

end Silmaril.Computability.MeasuredFamily
