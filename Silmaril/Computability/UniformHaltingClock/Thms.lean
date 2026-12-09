module

public import Silmaril.Computability.UniformHaltingClock.Defs
import Silmaril.Proofs.Computability.UniformHaltingClock.Equivalence

public section

namespace Silmaril.Computability.UniformHaltingClock

@[simp] theorem InputEncoding.binary_size (n : Nat) : InputEncoding.binary.size n = n.size :=
  Nat.size_eq_bits_len n

@[simp] theorem InputEncoding.unary_size (n : Nat) : InputEncoding.unary.size n = n :=
  Computability.unary_decode_encode_nat n

/-- At `2^k` the binary and unary lengths are `k+1` and `2^k`, respectively. -/
theorem InputEncoding.sizes_two_pow (k : Nat) :
    InputEncoding.binary.size (2 ^ k) = k + 1 ∧ InputEncoding.unary.size (2 ^ k) = 2 ^ k := by
  simp [Nat.size_pow]

/-- Redirecting rejection to a loop preserves each accepting halt's exact time. -/
theorem Program.firstHalt_acceptOnly (p : Program) (encoding : InputEncoding) (n steps : Nat) :
    (p.acceptOnly.machine encoding).haltCost.FirstHalt n steps ↔ p.Returns encoding n true steps :=
  Proofs.Computability.UniformHaltingClock.firstHaltAcceptOnly p encoding n steps

theorem Program.Returns.result_unique {p : Program} {encoding : InputEncoding} {n a b : Nat} {r s : Bool}
    (first : p.Returns encoding n r a) (second : p.Returns encoding n s b) : r = s :=
  Proofs.Computability.UniformHaltingClock.returnsUnique first second

theorem ClockKind.overhead_bound (kind : ClockKind) (clock overhead : PolynomialClock) :
    ∃ result : PolynomialClock, ∀ n, overhead.budget (n + kind.budget clock n) ≤ kind.budget result n :=
  Proofs.Computability.UniformHaltingClock.overheadBound kind clock overhead

/-- The compiled program decides first halt within the inclusive deadline.
Its clock pays for setup and simulation on every input. -/
theorem ClockedSimulation.returns {kind encoding source clock}
    (compiled : ClockedSimulation source encoding kind clock) :
    ∃ runtime : PolynomialClock, ∀ n, ∃ result steps,
      compiled.decider.Returns encoding n result steps ∧
      steps ≤ kind.budget runtime (encoding.size n) ∧
      (result = true ↔
        (source.machine encoding).haltCost.HaltsWithin n (kind.budget clock (encoding.size n))) :=
  Proofs.Computability.UniformHaltingClock.clockedSimulation_returns compiled

theorem hasClockedRecognizer_of_hasTimeDecider {kind encoding language}
    (decides : HasTimeDecider kind encoding language) : HasClockedRecognizer kind encoding language :=
  Proofs.Computability.UniformHaltingClock.hasClockedRecognizer_of_hasTimeDecider decides

theorem hasTimeDecider_of_clockedSimulation {kind encoding language source clock}
    (compiled : ClockedSimulation source encoding kind clock)
    (recognizes : (inputFamily encoding language).Recognizes (source.machine encoding).haltCost)
    (bound : (inputFamily encoding language).BoundedBy (source.machine encoding).haltCost (kind.budget clock)) :
    HasTimeDecider kind encoding language :=
  Proofs.Computability.UniformHaltingClock.hasTimeDecider_of_clockedSimulation compiled recognizes bound

theorem hasTimeDecider_of_hasClockedRecognizer {kind encoding language}
    (compile : ClockCompiler kind encoding) (recognizes : HasClockedRecognizer kind encoding language) :
    HasTimeDecider kind encoding language :=
  let ⟨source, clock, correct, bound⟩ := recognizes
  hasTimeDecider_of_clockedSimulation (compile source clock) correct bound

/-- An accepting first-halt clock and a total decider with a clock of the same kind
are equivalent when the clock compiler is available for this encoding and kind. -/
theorem hasClockedRecognizer_iff_hasTimeDecider {kind encoding language}
    (compile : ClockCompiler kind encoding) :
    HasClockedRecognizer kind encoding language ↔ HasTimeDecider kind encoding language :=
  ⟨hasTimeDecider_of_hasClockedRecognizer compile, hasClockedRecognizer_of_hasTimeDecider⟩

end Silmaril.Computability.UniformHaltingClock
