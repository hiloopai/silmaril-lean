module

public import Silmaril.Computability.MeasuredFamily.StepMachine.Defs
import Silmaril.Proofs.Computability.MeasuredFamily.StepMachine

@[expose] public section

namespace Silmaril.Computability.StepMachine

variable {Program State : Type*} (machine : StepMachine Program State)

theorem firstHaltWithin?_eq_some {source : State} {steps fuel : Nat} :
    machine.firstHaltWithin? source fuel = some steps ↔
      machine.FirstHalt source steps ∧ steps ≤ fuel :=
  Proofs.Computability.MeasuredFamily.StepMachine.firstHaltWithin?_eq_some

def haltCost : HaltCost Program where
  FirstHalt p := machine.FirstHalt (machine.initial p)
  unique {_ m n} first second :=
    Option.some.inj ((machine.firstHaltWithin?_eq_some.mpr ⟨first, Nat.le_max_left m n⟩).symm.trans
      (machine.firstHaltWithin?_eq_some.mpr ⟨second, Nat.le_max_right m n⟩))

def simulator : BoundedSimulator machine.haltCost where
  run p fuel := (machine.firstHaltWithin? (machine.initial p) fuel).isSome
  run_eq_true_iff _ _ := Option.isSome_iff_exists.trans (exists_congr fun _ =>
    machine.firstHaltWithin?_eq_some)

end Silmaril.Computability.StepMachine
