module

public import Silmaril.Machine.BNIL.VeIRCore

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIRCore

/-- A block charges one step per instruction and one for its terminator.
    This static bound is computed from the same module that `exec` consumes. -/
def blockCost (m : VeIRModule) : Nat :=
  (m.blocks.toList.map (·.body.size)).max?.getD 0 + 1

end Silmaril.Machine.BNIL.VeIRCore

namespace Silmaril.Machine.BNIL.VeIR

/-- Entry, initialization and exit each cost one block. Each invocation
    has one argument setup and at most five blocks per source iteration. -/
def fuelBound (m : VeIRCore.VeIRModule) (calls : List Invocation) (sourceFuel : Nat) : Nat :=
  (calls.length * (1 + 5 * sourceFuel) + 3) * VeIRCore.blockCost m

end Silmaril.Machine.BNIL.VeIR
