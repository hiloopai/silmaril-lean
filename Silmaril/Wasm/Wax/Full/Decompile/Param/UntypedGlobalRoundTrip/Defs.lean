module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs

/-! # The untyped `i32` literal global as a round-trip field

`let|const g = <lit>;`, with no `: valtype`, the decompiler's `i32` literal `litWax .i32 b` and no
attributes: its rendered text. The parser segment is `UntypedGlobalParse.untypedI32GlobalSeg`
(#9493).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- The rendered untyped global `let|const g = <lit>;` and its newline. -/
def untypedI32GlobalText (isMut : Bool) (g : String) (b : BitVec 32) : String :=
  mutText isMut ++ " " ++ g ++ " = " ++ String.ofList (signedChars b) ++ ";\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip
