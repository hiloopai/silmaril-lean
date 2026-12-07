module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Defs

/-! # The signed float literal with explicit locations

`signedFloatAt neg mag lo lop li` is `FloatParse.signedFloat neg mag` with every location a
parameter and every hint `{}`.
* Positive: the literal `mag`, at `lo`.
* Negative: `-mag`, with the `neg` node at `lo`, the operator at `lop` and the literal at `li`.
In the positive case `lop` and `li` are unused.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated

open Silmaril.Wasm.Wax.Full

/-- `±mag` at explicit locations, with empty hints. -/
def signedFloatAt (neg : Bool) (mag : String) (lo lop li : Loc) : Instr Loc :=
  if neg then .mk (.unOp ⟨.neg, lop⟩ (.mk (.float mag) li {})) lo {}
  else .mk (.float mag) lo {}

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated
