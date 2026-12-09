module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs

@[expose] public section

/-! # Branching casts and descriptor casts, dead code included

`fragKL` is `fragVL` (`CompleteConv`) plus `br_on_cast`, `br_on_cast_fail`,
`br_on_cast_desc_eq`, `br_on_cast_desc_eq_fail` and `ref.cast_desc_eq`, at any position and
nesting depth. Their annotations fix the operand and result types, so the checker pops and
pushes exactly the annotated types. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- `convFlat` and the casts with annotated types. -/
def castFlat (i : BInstr) : Bool :=
  convFlat i || match i with
    | .brOnCast .. | .brOnCastFail .. | .brOnCastDescEq .. | .brOnCastDescEqFail ..
    | .refCastDescEq _ => true
    | _ => false

/-- `fragVL` with the annotated casts. -/
abbrev fragKL : List BInstr → Bool := fragCL castFlat

end Silmaril.Wasm.Wax.Full.Validate
