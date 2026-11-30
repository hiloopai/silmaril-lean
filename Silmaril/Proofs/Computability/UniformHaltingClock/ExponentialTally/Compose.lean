module

public import Silmaril.Computability.UniformHaltingClock.ExponentialTally.Defs
import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Thms
import Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally.Doubling

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.PolynomialTally
open Silmaril.Computability.UniformHaltingClock.ExponentialTally

/-- Compose the polynomial countdown with its exact expansion and lift the
result to an actual TM2 preparation path. -/
theorem prepares (source : Program) (encoding : InputEncoding) (clock : PolynomialClock) :
    ((preparation (source.inputSymbol false) clock).setup source).Prepares encoding
      (ClockKind.exponential.budget clock) (preparationTime clock) := by
  let token := source.inputSymbol false
  refine Preparation.prepares_from_paths source (preparation token clock) encoding
    (ClockKind.exponential.budget clock) (preparationTime clock) fun word => ?_
  obtain ⟨steps, middleMemory, countdown, time⟩ :=
    PolynomialTally.prepare_word token clock.coefficient clock.degree clock.positive word
  obtain ⟨finalMemory, expansion⟩ := doublingPath token word (clock.budget word.length) middleMemory
  exact ⟨steps + doublingTime word.length (clock.budget word.length), finalMemory,
    (polynomial token clock.coefficient clock.degree).then_paths (doubling token) countdown expansion,
    Nat.add_le_add_right time _⟩

/-- The numeric fuel bounds both the countdown and the geometric-series cost. -/
theorem totalBound (clock : PolynomialClock) (size : Nat) :
    preparationTime clock size + (ClockKind.exponential.budget clock size + 1) ≤
    (6 * clock.degree + 20) * (size + ClockKind.exponential.budget clock size + 1) := by
  let rounds := clock.budget size
  let fuel := 2 ^ rounds
  have smaller : rounds ≤ fuel := Nat.le_of_lt Nat.lt_two_pow_self
  have prepare : preparationBound clock.degree size rounds ≤ preparationBound clock.degree size fuel :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left smaller size) 1)
  have expansion : doublingTime size rounds ≤ 7 * (size + fuel + 1) := by
    change 2 * (size + 1) + 3 * (fuel - 1) + 3 * rounds + (fuel + 2) ≤ _
    omega
  have simulate : fuel + 1 ≤ size + fuel + 1 := by omega
  calc
    _ ≤ preparationBound clock.degree size fuel + 7 * (size + fuel + 1) + (size + fuel + 1) :=
      Nat.add_le_add (Nat.add_le_add prepare expansion) simulate
    _ = _ := by
      change (6 * clock.degree + 12) * (size + fuel + 1) + 7 * (size + fuel + 1) + (size + fuel + 1) =
        (6 * clock.degree + 12 + 7 + 1) * (size + fuel + 1)
      rw [Nat.add_mul (6 * clock.degree + 12 + 7), Nat.add_mul (6 * clock.degree + 12), Nat.one_mul]

end Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally
