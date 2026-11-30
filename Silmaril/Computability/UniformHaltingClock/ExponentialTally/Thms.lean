module

public import Silmaril.Computability.UniformHaltingClock.ExponentialTally.Defs
public import Silmaril.Computability.UniformHaltingClock.Thms
import Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally.Doubling
import Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally.Compose

public section

namespace Silmaril.Computability.UniformHaltingClock.ExponentialTally

open PolynomialTally
open Silmaril.Semantics.Operational (StepsN)

/-- The expansion starts from any unary countdown, restores the word, and
returns exactly the power of two with scratch empty. -/
theorem doubling_path {α : Type} (token : α) (word : List α) (rounds : Nat) (memory : Memory α) :
    ∃ finalMemory, StepsN (doubling token).Edge (doublingTime word.length rounds)
      (some (doubling token).entry, memory, contentsOf word [] (List.replicate rounds ()))
      (none, finalMemory, contentsOf word [] (List.replicate (2 ^ rounds) ())) :=
  Proofs.Computability.UniformHaltingClock.ExponentialTally.doublingPath token word rounds memory

/-- Both stages satisfy the concrete TM2 initializer handoff at the stated cost. -/
theorem prepares (source : Program) (encoding : InputEncoding) (clock : PolynomialClock) :
    ((preparation (source.inputSymbol false) clock).setup source).Prepares encoding
      (ClockKind.exponential.budget clock) (preparationTime clock) :=
  Proofs.Computability.UniformHaltingClock.ExponentialTally.prepares source encoding clock

private def overhead (clock : PolynomialClock) : PolynomialClock := ⟨6 * clock.degree + 20, by omega, 1⟩

private theorem totalBound (clock : PolynomialClock) (size : Nat) :
    preparationTime clock size + (ClockKind.exponential.budget clock size + 1) ≤
      (overhead clock).budget (size + ClockKind.exponential.budget clock size) := by
  simpa only [overhead, PolynomialClock.budget, Nat.pow_one] using
    Proofs.Computability.UniformHaltingClock.ExponentialTally.totalBound clock size

/-- A concrete compiler for every exponential clock in this TM2 model. -/
def compiler (encoding : InputEncoding) : ClockCompiler .exponential encoding :=
  fun source clock =>
    ((preparation (source.inputSymbol false) clock).setup source).clockedSimulation encoding .exponential
      clock (overhead clock) (preparationTime clock) (prepares source encoding clock) (totalBound clock)

/-- Fixed finite TM2 on canonical Nat inputs admits the exponential
recognizer and total-decider equivalence for either encoding. -/
theorem hasExponentialClock_iff_hasExponentialDecider (encoding : InputEncoding) (language : Nat → Prop) :
    HasClockedRecognizer .exponential encoding language ↔ HasTimeDecider .exponential encoding language :=
  hasClockedRecognizer_iff_hasTimeDecider (compiler encoding)

end Silmaril.Computability.UniformHaltingClock.ExponentialTally
