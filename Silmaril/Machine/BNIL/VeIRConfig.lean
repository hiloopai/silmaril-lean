module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

/-- The initial segment of the arena has exactly the order of the return
    wire. Subsequent cells hold (value, initialized) pairs for local slots. -/
structure Config where
  p : Program
  layout : MemoryLayout
  calls : List Invocation
  capacity : Nat

def Config.byteBase (c : Config) : Nat := 1 + c.calls.length
def Config.count (c : Config) : Nat := c.byteBase + c.layout.totalSize
def Config.output (c : Config) : Nat := c.count + 1 + 3 * c.capacity

/-- Static call sites at the same depth may reuse a slice. An acyclic
    invocation has at most one active frame per function. -/
def Config.size (c : Config) : Nat :=
  c.output + 2 * c.p.functions.size * (c.p.functions.toList.map (·.locals)).max?.getD 0

end Silmaril.Machine.BNIL.VeIR.Plan
