module

public import Silmaril.Computability.MeasuredFamily.Defs
import Silmaril.Proofs.Computability.MeasuredFamily.Bounds

public section

namespace Silmaril.Computability.MeasuredFamily

variable {Problem Program : Type*} {family : MeasuredFamily Problem Program}
  {cost : HaltCost Program} {budget larger f : Nat → Nat}

theorem BoundedBy.mono (bound : family.BoundedBy cost budget)
    (le : ∀ n, budget n ≤ larger n) : family.BoundedBy cost larger := by
  intro x truth
  obtain ⟨steps, first, within⟩ := bound x truth
  exact ⟨steps, first, within.trans (le _)⟩

/-- Upgrading the eventual bound requires bounded costs below each cutoff.
At a size where the comparison function vanishes, a global bound also
requires an immediate halt for every true instance. -/
theorem globalBigO_iff :
    family.GlobalBigO cost f ↔
      family.EventuallyBigO cost f ∧ family.LocallyBounded cost ∧
        (∀ x, family.truth x → f (family.size x) = 0 → cost.FirstHalt (family.program x) 0) :=
  Proofs.Computability.MeasuredFamily.globalBigO_iff

theorem globalBigO_iff_of_positive (positive : ∀ n, 0 < f n) :
    family.GlobalBigO cost f ↔ family.EventuallyBigO cost f ∧ family.LocallyBounded cost :=
  globalBigO_iff.trans
    ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨eventual, localBound⟩ =>
      ⟨eventual, localBound, fun x _ zero => (Nat.ne_of_gt (positive (family.size x)) zero).elim⟩⟩

/-- For a recognizer, running with this budget decides every instance exactly
if and only if the budget covers all first halts on true instances. -/
theorem clocked_correct_iff (sim : BoundedSimulator cost) (recognizes : family.Recognizes cost) :
    (∀ x, family.clocked sim budget x = true ↔ family.truth x) ↔ family.BoundedBy cost budget :=
  ⟨fun correct x truth => (sim.run_eq_true_iff _ _).mp ((correct x).mpr truth),
    fun bound x => (sim.run_eq_true_iff _ _).trans
      ⟨fun ⟨steps, first, _⟩ => (recognizes x).mp ⟨steps, first⟩, bound x⟩⟩

/-- For a recognizer with a certified simulator, a polynomial bound is
equivalent to the existence of a polynomial clock that decides every input. -/
theorem polynomiallyBounded_iff_exists_clocked_correct (sim : BoundedSimulator cost)
    (recognizes : family.Recognizes cost) :
    family.PolynomiallyBounded cost ↔
      ∃ clock : PolynomialClock, ∀ x, family.clocked sim clock.budget x = true ↔ family.truth x :=
  exists_congr fun _ => (clocked_correct_iff sim recognizes).symm

theorem PolynomiallyBounded.exponentiallyBounded (bound : family.PolynomiallyBounded cost) :
    family.ExponentiallyBounded cost :=
  let ⟨clock, covers⟩ := bound
  ⟨clock, covers.mono fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩

/-- Exponential deadlines give the same exact decision criterion for a
recognizer with a certified simulator. -/
theorem exponentiallyBounded_iff_exists_clocked_correct (sim : BoundedSimulator cost)
    (recognizes : family.Recognizes cost) :
    family.ExponentiallyBounded cost ↔
      ∃ exponent : PolynomialClock,
        ∀ x, family.clocked sim exponent.exponentialBudget x = true ↔ family.truth x :=
  exists_congr fun _ => (clocked_correct_iff sim recognizes).symm

/-- Polynomial bounds survive a size translation and a simulation with
polynomial step overhead on true instances. The shifts cover size zero
and immediate source halts. -/
theorem PolynomiallyBounded.transport {Input Code : Type*}
    {target : MeasuredFamily Input Code} {targetCost : HaltCost Code}
    (bound : family.PolynomiallyBounded cost) (translate : Input → Problem)
    {A a B b : Nat} (positive : 0 < A)
    (sizeBound : ∀ x, family.size (translate x) + 1 ≤ B * (target.size x + 1) ^ b)
    (truth : ∀ x, target.truth x → family.truth (translate x))
    (stepBound : ∀ x steps, cost.FirstHalt (family.program (translate x)) steps →
      target.truth x → targetCost.HaltsWithin (target.program x) (A * (steps + 1) ^ a)) :
    target.PolynomiallyBounded targetCost :=
  Proofs.Computability.MeasuredFamily.polynomiallyBounded_transport bound translate positive
    sizeBound truth stepBound

end Silmaril.Computability.MeasuredFamily
