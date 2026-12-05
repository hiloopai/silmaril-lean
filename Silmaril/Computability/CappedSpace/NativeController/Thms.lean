module

public import Silmaril.Computability.CappedSpace.NativeController.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Silmaril.Proofs.Computability.CappedSpace.NativeController.Decision

public section

namespace Silmaril.Computability.CappedSpace.NativeController

open Silmaril.Semantics.Operational (StepsN)

deriving instance Fintype for Pending
deriving instance Fintype for State

theorem initial_inside : physicalWindow.Contains initial.head := by decide

theorem physical_width : physicalWindow.width = 6 := rfl

/-- For any two-state binary simulator and acceptance predicate, the native
prepared run stays in six physical cells and halts with the fixed-window
decider's Boolean result. -/
theorem decide_native (m : Simulator) (accept : Bool → Bool) :
    ∃ n final, StepsN (TapeWindow.WindowStep physicalWindow (machine m accept)) n initial final ∧
      final.state = .halted (TapeWindow.decide simulationWindow m accept) ∧ (machine m accept).step final = none :=
  Proofs.Computability.CappedSpace.NativeController.decide_native m accept

end Silmaril.Computability.CappedSpace.NativeController
