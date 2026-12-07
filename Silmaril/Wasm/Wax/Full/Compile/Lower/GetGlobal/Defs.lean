module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # Lowering a read of a name that is not a local

Equations for production lowering of `get x` when `x` is not a local, with the registered lanes
`Lower.lanesWith L`, live in `Thms`. No definition restates the dispatcher. -/

namespace Silmaril.Wasm.Wax.Full.Lower.GetGlobal

end Silmaril.Wasm.Wax.Full.Lower.GetGlobal
