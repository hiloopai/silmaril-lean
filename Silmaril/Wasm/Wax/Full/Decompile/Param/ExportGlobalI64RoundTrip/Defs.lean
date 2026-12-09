module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! # Exported `i64` constant globals as round-trip fields

`#[export = "name"]` on its own line, then `let|const g: i64 = (<lit> : i64);`: the rendered text
and the parser segment (`ExportGlobalParse`, #9411, with the `i64` literal cursor of
`GlobalI64RoundTrip`, #9442).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

/-- The rendered exported `i64` global. -/
def exportI64GlobalText (name : String) (isMut : Bool) (g : String) (b : BitVec 64) : String :=
  exportText name ++ i64GlobalText isMut g b

/-- The exported `i64` global as a field segment; the literal cursor's fuel offset is `6`. -/
def exportI64GlobalSeg (name : String) (isMut : Bool) (g : String) (b : BitVec 64) : FieldSeg :=
  exportGlobalSeg name isMut g .i64 (leafKinds .i64 2 b) 6 (litWax .i64 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip
