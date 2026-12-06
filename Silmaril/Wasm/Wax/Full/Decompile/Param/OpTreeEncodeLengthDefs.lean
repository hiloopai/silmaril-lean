module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Upper bound on the encoded instruction bytes of an operator tree. -/
def instrBound : OpTree → Nat
  | .param _ => 2
  | .bin _ a b => instrBound a + instrBound b + 1

end Silmaril.Wasm.Wax.Full.Decompile.Param
