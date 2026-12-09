module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs

/-! # Exported `i32` constant globals as round-trip fields

`#[export = "name"]` on its own line, then `let|const g: i32 = <lit>;`: the rendered text and the
parser segment (`ExportGlobalParse`, #9411, with the literal cursor of `GlobalRoundTrip`, #9438).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

/-- The rendered attribute line `#[export = "name"]` and its newline. -/
def exportText (name : String) : String :=
  "#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]\n"

/-- The rendered exported global. -/
def exportI32GlobalText (name : String) (isMut : Bool) (g : String) (b : BitVec 32) : String :=
  exportText name ++ i32GlobalText isMut g b

/-- The exported global as a field segment; the literal cursor's fuel offset is `4`. -/
def exportI32GlobalSeg (name : String) (isMut : Bool) (g : String) (b : BitVec 32) : FieldSeg :=
  exportGlobalSeg name isMut g .i32 (signedKinds b) 4 (litWax .i32 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
