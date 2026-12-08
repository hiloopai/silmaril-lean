module

public import Silmaril.Machine.BNIL.VeIRConfig

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

/-- Initialize the wire prefix, including every unused trace word. Snapshot
    cells start with the unwritten sentinel, distinct from all byte values. -/
def boot (c : Config) : List Write :=
  (List.range c.output).map fun i =>
    (num i, num (if c.byteBase ≤ i ∧ i < c.count then 256 else 0))

def readSpan (base length : Nat) : List Word :=
  (List.range' base length).map cell

/-- The arena prefix is laid out in exactly the order expected by decodeWire. -/
def finish (c : Config) : Exit :=
  .ret ([cell 0] ++ readSpan 1 c.calls.length ++ readSpan c.byteBase c.layout.totalSize ++
    [cell c.count] ++ readSpan (c.count + 1) (3 * c.capacity))

/-- A source exception exposes no partial result. The flag is the only
    observation on this path. Fixed padding keeps the return ABI decodable. -/
def trapped (c : Config) : Exit :=
  .ret (num 1 :: List.replicate (c.output - 1) (num 0))

end Silmaril.Machine.BNIL.VeIR.Plan
