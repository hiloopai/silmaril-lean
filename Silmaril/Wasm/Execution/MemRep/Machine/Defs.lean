module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Wasm.Execution.MemRep.Defs

/-! A deterministic machine view of one Wasm linear memory. -/

@[expose] public section

namespace Silmaril.Wasm.Execution.MemRep

/-- Observe one byte at a time through the representation. Building the view never calls
`toBytes`. Wasm still checks the extent of a complete request, even an empty one. -/
def toMachine {R : Type} [MemRep R] (m : R) : Machine.Memory :=
  Machine.Memory.ofReader fun i => (readBytes m i 1).bind fun b => b.data[0]?

end Silmaril.Wasm.Execution.MemRep
