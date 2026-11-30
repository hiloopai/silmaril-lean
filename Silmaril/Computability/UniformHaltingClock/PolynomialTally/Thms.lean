module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs
public import Silmaril.Computability.UniformHaltingClock.Thms
import Silmaril.Computability.MeasuredFamily.Thms
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Majorant
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Realization
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Arithmetic
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Sequence

public section

namespace Silmaril.Computability.UniformHaltingClock.PolynomialTally

open Silmaril.Semantics.Operational (StepsN)

/-- Sequencing preparation routines preserves both paths and adds their costs. -/
theorem Preparation.then_paths {α L R : Type} (left : Preparation α L) (right : Preparation α R)
    {m n : Nat} {initialMemory middleMemory finalMemory : Memory α} {initial middle final : Contents α}
    (prepares : StepsN left.Edge m (some left.entry, initialMemory, initial) (none, middleMemory, middle))
    (continues : StepsN right.Edge n (some right.entry, middleMemory, middle) (none, finalMemory, final)) :
    StepsN (left.then right).Edge (m + n) (some (left.then right).entry, initialMemory, initial)
      (none, finalMemory, final) :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.thenPaths left right prepares continues

/-- A path restoring the raw word with an empty scratch stack and the desired
fuel tally establishes the TM2 initializer contract at the same cost. -/
theorem Preparation.prepares_from_paths (source : Program) {L : Type}
    (prep : Preparation (Symbol source) L) (encoding : InputEncoding) (budget timeBound : Nat → Nat)
    (paths : ∀ word : List (Symbol source), ∃ steps memory,
      StepsN prep.Edge steps (some prep.entry, none, contentsOf word [] [])
        (none, memory, contentsOf word [] (List.replicate (budget word.length) ())) ∧
      steps ≤ timeBound word.length) : (prep.setup source).Prepares encoding budget timeBound :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.preparesFromPaths source prep encoding budget timeBound paths

/-- Costed preparation on a raw word, independent of the source simulator. -/
theorem prepare_word {α : Type} (token : α) (c k : Nat) (positive : 0 < c) (word : List α) :
    ∃ steps memory,
      StepsN (polynomial token c k).Edge steps (some (polynomial token c k).entry, none, contentsOf word [] [])
        (none, memory, contentsOf word [] (List.replicate (c * (word.length + 1) ^ k) ())) ∧
      steps ≤ preparationBound k word.length (c * (word.length + 1) ^ k) :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.prepareWord token c k positive word

/-- Preparation restores the initial source configuration and constructs the
exact unary fuel for any positive coefficient and any natural degree. -/
theorem prepares (source : Program) (encoding : InputEncoding) (clock : PolynomialClock) :
    (setup source clock.coefficient clock.degree).Prepares encoding (ClockKind.polynomial.budget clock)
      (fun size => preparationBound clock.degree size (ClockKind.polynomial.budget clock size)) :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.prepares source encoding clock

private def overhead (clock : PolynomialClock) : PolynomialClock := ⟨6 * clock.degree + 13, by omega, 1⟩

private theorem totalBound (clock : PolynomialClock) (size : Nat) :
    preparationBound clock.degree size (ClockKind.polynomial.budget clock size) +
      (ClockKind.polynomial.budget clock size + 1) ≤
    (overhead clock).budget (size + ClockKind.polynomial.budget clock size) := by
  let fuel := ClockKind.polynomial.budget clock size
  have extra : fuel + 1 ≤ size + fuel + 1 := by omega
  have oneMore := Nat.add_le_add_left extra ((6 * clock.degree + 12) * (size + fuel + 1))
  simpa only [preparationBound, overhead, PolynomialClock.budget, Nat.pow_one,
    show 6 * clock.degree + 13 = 6 * clock.degree + 12 + 1 from rfl, Nat.add_mul, Nat.one_mul] using oneMore

/-- A concrete compiler for every polynomial clock of the selected encoding. -/
def compiler (encoding : InputEncoding) : ClockCompiler .polynomial encoding :=
  fun source clock =>
    (setup source clock.coefficient clock.degree).clockedSimulation encoding .polynomial clock
      (overhead clock) _ (prepares source encoding clock) (totalBound clock)

/-- Every natural-coefficient polynomial evaluation is bounded by one clock. -/
theorem polynomial_majorant (p : Polynomial Nat) : ∃ clock : PolynomialClock, ∀ n, p.eval n ≤ clock.budget n :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.majorant p

/-- For the fixed finite TM2 model on canonical Nat inputs, polynomial
accepting clocks and total polynomial-time deciders are equivalent. -/
theorem hasPolynomialClock_iff_hasPolynomialDecider (encoding : InputEncoding) (language : Nat → Prop) :
    HasClockedRecognizer .polynomial encoding language ↔ HasTimeDecider .polynomial encoding language :=
  hasClockedRecognizer_iff_hasTimeDecider (compiler encoding)

/-- A bound expressed directly as a natural-coefficient polynomial also
suffices, since one compiled clock majorizes it at every input size. -/
theorem hasPolynomialDecider_of_polynomial_bound {source : Program} {encoding : InputEncoding}
    {language : Nat → Prop} (p : Polynomial Nat)
    (recognizes : (inputFamily encoding language).Recognizes (source.machine encoding).haltCost)
    (bound : (inputFamily encoding language).BoundedBy (source.machine encoding).haltCost p.eval) :
    HasTimeDecider .polynomial encoding language :=
  let ⟨clock, le⟩ := polynomial_majorant p
  hasTimeDecider_of_clockedSimulation (compiler encoding source clock) recognizes (bound.mono le)

end Silmaril.Computability.UniformHaltingClock.PolynomialTally
