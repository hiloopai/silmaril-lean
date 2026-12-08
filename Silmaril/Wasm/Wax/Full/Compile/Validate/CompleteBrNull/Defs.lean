module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompletePoly.Defs

@[expose] public section

/-! # `br_on_null` and `br_on_non_null`, dead code included

`fragBL` is `fragPL` (`CompletePoly`) plus `br_on_null` and `br_on_non_null`, at any
position and nesting depth. On a bottom operand these produce, or test, the bottom
reference type (`DeclBot`: `brOnNullBot`, `brOnNonNullBot`). -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- `polyFlat` and the null branches. -/
def brNullFlat (i : BInstr) : Bool :=
  polyFlat i || match i with
    | .brOnNull _ | .brOnNonNull _ => true
    | _ => false

/-- `fragPL` with `br_on_null` and `br_on_non_null`. -/
abbrev fragBL : List BInstr → Bool := fragCL brNullFlat

end Silmaril.Wasm.Wax.Full.Validate
