module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Runtime

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

theorem mem_closedPrograms {term : Term} {n : Nat} :
    term ∈ closedPrograms n ↔ Closed term ∧ (encode term).length ≤ n :=
  Proofs.mem_closedPrograms

theorem mem_haltingRuntimes {steps n : Nat} :
    steps ∈ haltingRuntimes n ↔ ∃ term result, term ∈ closedPrograms n ∧
      HaltsIn term steps result :=
  Proofs.mem_haltingRuntimes

/-- Each exact halting runtime is bounded by the busy beaver value at any sufficient bit size. -/
theorem le_busyBeaver {term result : Term} {steps n : Nat}
    (size : (encode term).length ≤ n) (run : HaltsIn term steps result) :
    steps ≤ busyBeaver n :=
  Proofs.le_busyBeaver size run

/-- The busy beaver value is the least upper bound on the exact halting runtimes. -/
theorem busyBeaver_le {n bound : Nat}
    (upper : ∀ term steps result, (encode term).length ≤ n →
      HaltsIn term steps result → steps ≤ bound) : busyBeaver n ≤ bound :=
  Proofs.busyBeaver_le upper

theorem busyBeaver_mono : Monotone busyBeaver := by
  intro m n size
  exact busyBeaver_le fun _ _ _ termSize run => le_busyBeaver (termSize.trans size) run

/-- Whenever the runtime set is nonempty, some candidate realizes its maximum. -/
theorem exists_haltsIn_busyBeaver {n : Nat} (hasHalt : (haltingRuntimes n).Nonempty) :
    ∃ term result, term ∈ closedPrograms n ∧ HaltsIn term (busyBeaver n) result :=
  Proofs.exists_haltsIn_busyBeaver hasHalt

/-- The identity fits in four bits, the minimum size of any closed program. -/
theorem exists_closedProgram_iff {n : Nat} : (closedPrograms n).Nonempty ↔ 4 ≤ n :=
  Proofs.exists_closedProgram_iff

theorem busyBeaver_attained_iff {n : Nat} :
    (∃ term result, term ∈ closedPrograms n ∧ HaltsIn term (busyBeaver n) result) ↔ 4 ≤ n :=
  Proofs.busyBeaver_attained_iff

theorem haltWithin_eq_some_iff {fuel steps : Nat} {term result : Term} :
    haltWithin fuel term = some (steps, result) ↔ steps ≤ fuel ∧ HaltsIn term steps result :=
  Proofs.haltWithin_eq_some_iff

theorem haltBitsWithin_eq_some_iff {fuel steps : Nat} {bits : List Bool} {result : Term} :
    haltBitsWithin fuel bits = some (steps, result) ↔
      ∃ term, decode bits = some term ∧ steps ≤ fuel ∧ HaltsIn term steps result :=
  Proofs.haltBitsWithin_eq_some_iff

/-- An exact bit program attains the maximum if and only if the size budget is at least four. -/
theorem busyBeaver_attained_by_bits_iff {n : Nat} :
    (∃ bits result, bits.length ≤ n ∧
      haltBitsWithin (busyBeaver n) bits = some (busyBeaver n, result)) ↔ 4 ≤ n :=
  Proofs.busyBeaver_attained_by_bits_iff

/-- With a budget at least the busy beaver value for the input size bound, a bounded run
succeeds exactly on bit programs that normalize. -/
theorem haltBitsWithin_of_busyBeaver_le_iff {n fuel : Nat} {bits : List Bool}
    (size : bits.length ≤ n) (budget : busyBeaver n ≤ fuel) :
    (haltBitsWithin fuel bits).isSome = true ↔
      ∃ term, decode bits = some term ∧ Halts term :=
  Proofs.haltBitsWithin_of_busyBeaver_le_iff size budget

theorem haltBitsWithin_busyBeaver_iff {n : Nat} {bits : List Bool} (size : bits.length ≤ n) :
    (haltBitsWithin (busyBeaver n) bits).isSome = true ↔
      ∃ term, decode bits = some term ∧ Halts term :=
  haltBitsWithin_of_busyBeaver_le_iff size le_rfl

theorem busyBeaver_eq_zero_of_lt_ten {n : Nat} (size : n < 10) : busyBeaver n = 0 :=
  Proofs.busyBeaver_eq_zero_of_lt_ten size

/-- `λx.(λy.y) x` attains the one-step maximum for ten bits. -/
theorem busyBeaver_ten : busyBeaver 10 = 1 := Proofs.busyBeaver_ten

/-- Applying `λx.x x` to the identity takes two contractions in fourteen bits. -/
theorem two_le_busyBeaver_fourteen : 2 ≤ busyBeaver 14 := Proofs.two_le_busyBeaver_fourteen

end Silmaril.Calculi.BusyBeaver.BinaryLambda
