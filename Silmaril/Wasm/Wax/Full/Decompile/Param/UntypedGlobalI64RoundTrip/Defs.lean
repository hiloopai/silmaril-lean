module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Defs

/-! # The untyped `i64` literal global as a round-trip field

`let|const g = (<lit> : i64);`, with no `: valtype` on the global, the decompiler's `i64` literal
`litWax .i64 b` and no attributes: its rendered text. The `: i64` inside the parentheses is the
literal's own ascription (`LexInt.leafText .i64`), which the renderer always prints. The parser
segment is `UntypedGlobalParse.untypedI64GlobalSeg` (#9493).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- The rendered untyped global `let|const g = (<lit> : i64);` and its newline. -/
def untypedI64GlobalText (isMut : Bool) (g : String) (b : BitVec 64) : String :=
  mutText isMut ++ " " ++ g ++ " = " ++ String.ofList (leafText .i64 2 b) ++ ";\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip
