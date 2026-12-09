module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The decompiler's signed float literal, without the `f32` ascription: the leaf `.float mag`,
negated with `.neg` when `neg` (as in `Convert.floatLit`). -/
def signedFloat (neg : Bool) (mag : String) : Instr Loc :=
  if neg then Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.float mag)))
  else Convert.mk (.float mag)

end Silmaril.Wasm.Wax.Full.Decompile.Param
