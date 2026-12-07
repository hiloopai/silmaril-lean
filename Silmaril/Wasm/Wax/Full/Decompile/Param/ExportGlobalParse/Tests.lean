module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Defs

/-! Executable checks: the renderer prints an exported global as the segment's text, and a mixed
text lexes to the segment tokens and parses to the segment targets, up to locations. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

def egSeg : FieldSeg :=
  exportGlobalSeg "g" true "g_0" .f64 (floatSignedKinds true "1.5") 4 (signedFloat true "1.5")

def mixSrc : String :=
  "#[export = \"g\"]\nlet g_0: f64 = -1.5;\nconst g_1: f64 = 2.0;\n"

def mixSegs : List FieldSeg := [egSeg, f64GlobalSeg false "g_1" false "2.0"]

#guard Render.field egSeg.target.desc == .ok "#[export = \"g\"]\nlet g_0: f64 = -1.5;\n"

#guard match lex mixSrc.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == segsToks mixSegs ++ [.eof]
  | .error _ => false

#guard match parseString mixSrc with
  | .ok p => relocModule Loc.dummy p == mixSegs.map FieldSeg.target
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Tests
