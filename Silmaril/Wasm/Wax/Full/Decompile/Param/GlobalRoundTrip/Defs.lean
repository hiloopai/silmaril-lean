module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs

/-! # The defined `i32` constant global as a round-trip field

`let|const g: i32 = <lit>;` with the decompiler's `i32` literal `litWax .i32 b` and no
attributes: its rendered text and its parser segment.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- The rendered global `let|const g: i32 = <lit>;` and its newline. -/
def i32GlobalText (isMut : Bool) (g : String) (b : BitVec 32) : String :=
  mutText isMut ++ " " ++ g ++ ": i32 = " ++ String.ofList (signedChars b) ++ ";\n"

/-- The global as a field segment: the literal's expression cursor needs fuel offset `4`. -/
def i32GlobalSeg (isMut : Bool) (g : String) (b : BitVec 32) : FieldSeg :=
  globalSeg isMut g .i32 (signedKinds b) 4 (litWax .i32 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
