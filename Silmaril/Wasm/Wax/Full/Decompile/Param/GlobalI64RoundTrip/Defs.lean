module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs

/-! # The defined `i64` constant global as a round-trip field

`let|const g: i64 = (<lit> : i64);` with the decompiler's `i64` literal `litWax .i64 b`, which the
renderer always prints parenthesized and ascribed, and no attributes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- The rendered global `let|const g: i64 = (<lit> : i64);` and its newline. -/
def i64GlobalText (isMut : Bool) (g : String) (b : BitVec 64) : String :=
  mutText isMut ++ " " ++ g ++ ": i64 = " ++ String.ofList (leafText .i64 2 b) ++ ";\n"

/-- The global as a field segment: the literal's expression cursor needs fuel offset `6`. -/
def i64GlobalSeg (isMut : Bool) (g : String) (b : BitVec 64) : FieldSeg :=
  globalSeg isMut g .i64 (leafKinds .i64 2 b) 6 (litWax .i64 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
