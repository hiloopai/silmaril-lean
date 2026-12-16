module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs

public section
namespace Silmaril.Machine.SQLiteSIMD

export Silmaril.Machine.MachineIR.Plan.Vector
  (next address Write Write.xmm Write.gpr Write.memory Write.commit Input Input.reg Input.legacy
   Input.sse2 Input.packed access Input.read Combine Combine.copy Combine.binary Combine.shuffle32
   Combine.shiftBytes Combine.integer Combine.shuffle Combine.shufflePair Combine.logic
   Combine.eval Effect Effect.clear Effect.vector Effect.widen Effect.narrow Effect.store
   Effect.storeLow Effect.insert Effect.extract Effect.half read16 Effect.compute Summary
   Summary.mk Summary.length Summary.effect Summary.eval legacyInput simd sse2Input sse2
   packedInput packed summarize fromBytes backend)

end Silmaril.Machine.SQLiteSIMD
