module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs

@[expose] public section

/-! # Lowering commutation for scalar functions: definitions

* `sigNames sign`: the named parameters of a signature, in order. `Lower.Check.checkUniqueParams`
  (#8031) rejects a signature in which one repeats.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

/-- The named parameters of a signature, in order. -/
def sigNames (sign : Wax.Full.FuncType) : List String :=
  sign.params.filterMap (·.desc.1.map (·.desc))

end Silmaril.Wasm.Wax.Full.Fragment
