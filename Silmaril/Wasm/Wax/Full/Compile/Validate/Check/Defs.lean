module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Emit.Defs

@[expose] public section

/-! # The full-target validator as an emission check

`TargetCheck.validate cd` plugs `checkModule` into the checked emission of
`Full.Emit` (`emit`). A module is emitted only if the validator accepts it. An
out-of-scope verdict also blocks emission ("not validated"), so emission fails closed.
`cd` is upstream's `-X custom-descriptors`.
-/

namespace Silmaril.Wasm.Wax.Full

open Target Validate

def TargetCheck.validate (cd : Bool := true) : TargetCheck where
  name := "validate"
  check m := match checkModule m cd with
    | .ok => .ok ()
    | .invalid msg => .error msg
    | .outOfScope msg => .error s!"not validated: {msg}"

end Silmaril.Wasm.Wax.Full
