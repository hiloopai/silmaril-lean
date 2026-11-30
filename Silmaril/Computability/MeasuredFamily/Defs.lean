module

public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Measured program families

A problem-to-beaver family assigns a program to each instance. The program
signals a true instance by halting. The cost measure counts transitions to
the first halt in the chosen model, and the size measure is supplied separately.
-/

@[expose] public section

namespace Silmaril.Computability

/-- The graph of the partial first-halt cost. An initially halted program has
cost zero. A program with no halt has no cost witness. -/
structure HaltCost (Program : Type*) where
  FirstHalt : Program → Nat → Prop
  unique : ∀ ⦃p m n⦄, FirstHalt p m → FirstHalt p n → m = n

def HaltCost.Halts {Program : Type*} (cost : HaltCost Program) (p : Program) : Prop :=
  ∃ steps, cost.FirstHalt p steps

/-- The deadline is inclusive. -/
def HaltCost.HaltsWithin {Program : Type*} (cost : HaltCost Program) (p : Program)
    (fuel : Nat) : Prop :=
  ∃ steps, cost.FirstHalt p steps ∧ steps ≤ fuel

structure MeasuredFamily (Problem Program : Type*) where
  program : Problem → Program
  truth : Problem → Prop
  size : Problem → Nat

/-- An executable bounded test with an exact specification at every deadline. -/
structure BoundedSimulator {Program : Type*} (cost : HaltCost Program) where
  run : Program → Nat → Bool
  run_eq_true_iff : ∀ p fuel, run p fuel = true ↔ cost.HaltsWithin p fuel

/-- A budget of the form `coefficient * (size + 1)^degree`, including at size zero. -/
structure PolynomialClock where
  coefficient : Nat
  positive : 0 < coefficient
  degree : Nat

def PolynomialClock.budget (clock : PolynomialClock) (n : Nat) : Nat :=
  clock.coefficient * (n + 1) ^ clock.degree

/-- The budget `2 ^ (coefficient * (size + 1)^degree)` uses the same
explicit constants as its polynomial exponent. -/
def PolynomialClock.exponentialBudget (exponent : PolynomialClock) (n : Nat) : Nat :=
  2 ^ exponent.budget n

namespace MeasuredFamily

variable {Problem Program : Type*} (family : MeasuredFamily Problem Program)
  (cost : HaltCost Program)

/-- The family halts exactly on the true instances. -/
def Recognizes : Prop :=
  ∀ x, cost.Halts (family.program x) ↔ family.truth x

/-- One size-dependent budget bounds the first halt on every true instance. -/
def BoundedBy (budget : Nat → Nat) : Prop :=
  ∀ x, family.truth x → cost.HaltsWithin (family.program x) (budget (family.size x))

/-- A single positive multiplier works on every true instance at every size. -/
def GlobalBigO (f : Nat → Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ family.BoundedBy cost (fun n => C * f n)

/-- A single positive multiplier works on all true instances in every
sufficiently large size fiber. The filter is on sizes. -/
def EventuallyBigO (f : Nat → Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ᶠ n in Filter.atTop, ∀ x, family.size x = n → family.truth x →
    cost.HaltsWithin (family.program x) (C * f n)

/-- Each bounded range of sizes admits a common budget on its true instances.
The range can contain infinitely many instances. -/
def LocallyBounded : Prop :=
  ∀ cutoff, ∃ B, ∀ x, family.size x < cutoff → family.truth x →
    cost.HaltsWithin (family.program x) B

def PolynomiallyBounded : Prop :=
  ∃ clock : PolynomialClock, family.BoundedBy cost clock.budget

def ExponentiallyBounded : Prop :=
  ∃ exponent : PolynomialClock, family.BoundedBy cost exponent.exponentialBudget

variable {cost} in
/-- Run the simulator up to the supplied budget and reject on timeout. -/
def clocked (sim : BoundedSimulator cost) (budget : Nat → Nat) (x : Problem) : Bool :=
  sim.run (family.program x) (budget (family.size x))

end MeasuredFamily
end Silmaril.Computability
