module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs

/-! Executable checks: rendered imports lex to the segment tokens, and production `parseString`
reads a mixed text to the segment targets, up to locations. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

def mixSrc : String :=
  "import \"env\" fn f_0: t_0;\nimport \"env\" let g_0: i32;\nconst g_1: f64 = 2.5;\n" ++
  "#[export = \"a\"]\nfn f_1: t_0() -> i32 { -3; }\n"

def mixSegs : List FieldSeg :=
  [fnImportSeg "env".toUTF8.toList "f_0" "t_0", globalImportSeg "env".toUTF8.toList true "g_0" .i32,
   f64GlobalSeg false "g_1" false "2.5", constFnSeg 1 "a" (-3)]

#guard match lex mixSrc.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == segsToks mixSegs ++ [.eof]
  | .error _ => false

#guard match parseString mixSrc with
  | .ok p => relocModule Loc.dummy p == mixSegs.map FieldSeg.target
  | .error _ => false

-- The production renderer prints the two import targets as the texts above.
#guard Render.field (fnImportTarget "env".toUTF8.toList "f_0" "t_0").desc ==
  .ok "import \"env\" fn f_0: t_0;\n"
#guard Render.field (globalImportTarget "env".toUTF8.toList true "g_0" .i32).desc ==
  .ok "import \"env\" let g_0: i32;\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Tests
