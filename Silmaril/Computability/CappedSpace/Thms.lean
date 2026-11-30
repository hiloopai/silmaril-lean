module

public import Silmaril.Computability.CappedSpace.Defs
import Silmaril.Proofs.Computability.CappedSpace.Decision

public section

namespace Silmaril.Computability.CappedSpace.Machine

open Silmaril.Semantics.Operational (StepsN)

variable {Config : Type*} {machine : Machine Config} {cap length count : Nat} {source final : Config}

/-- All prefixes up to the run's length stay within the cap, including the
empty prefix at `source` and the full prefix at `final`. -/
theorem respectsCap_iff :
    machine.RespectsCap cap length source final ↔
      StepsN machine.Step length source final ∧
        ∀ n current, n ≤ length → StepsN machine.Step n source current → machine.space current ≤ cap :=
  Proofs.Computability.CappedSpace.respectsCap_iff

theorem simulate_eq_false_of_overflow (fuel : Nat) (overflow : cap < machine.space source) :
    machine.simulate cap source fuel = false := by
  cases fuel <;> simp [simulate, Nat.not_le.mpr overflow]

/-- Fuel counts transitions. The acceptance check at the fuel boundary is included. -/
theorem simulate_eq_true_iff {fuel : Nat} : machine.simulate cap source fuel = true ↔
    ∃ length final, length ≤ fuel ∧ machine.AcceptingRun cap length source final :=
  Proofs.Computability.CappedSpace.simulate_eq_true_iff

/-- A cap-respecting halt has `length` distinct pre-halting configurations and
one distinct final configuration. -/
theorem length_succ_le_of_halt (bound : machine.CapBound cap count)
    (run : machine.RespectsCap cap length source final) (halted : machine.step final = none) :
    length + 1 ≤ count :=
  Proofs.Computability.CappedSpace.length_succ_le_of_halt bound run halted

/-- At the configuration bound, the Boolean answer characterizes the existence
of an accepting cap-respecting run of any length. -/
theorem decide_eq_true_iff (bound : machine.CapBound cap count) :
    machine.decide cap count source = true ↔ ∃ length final, machine.AcceptingRun cap length source final :=
  Proofs.Computability.CappedSpace.decide_eq_true_iff bound

theorem decide_eq_false_iff (bound : machine.CapBound cap count) :
    machine.decide cap count source = false ↔ ¬ ∃ length final, machine.AcceptingRun cap length source final :=
  Bool.eq_false_iff.trans (not_congr (decide_eq_true_iff bound))

end Silmaril.Computability.CappedSpace.Machine
