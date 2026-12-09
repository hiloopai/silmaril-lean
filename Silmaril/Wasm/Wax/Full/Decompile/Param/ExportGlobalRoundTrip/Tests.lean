module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs

/-! Executable regression: the exported global renders as `exportI32GlobalText` (including an
escaped export name), and a mixed module with exported globals at nonzero offsets renders and
re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

#guard Render.field (exportI32GlobalSeg "g" true "g_0" (BitVec.ofInt 32 (-5))).target.desc ==
  .ok "#[export = \"g\"]\nlet g_0: i32 = -5;\n"
#guard Render.field (exportI32GlobalSeg "a\"b" false "g_1" 7).target.desc ==
  .ok (exportI32GlobalText "a\"b" false "g_1" 7)

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (exportI32GlobalSeg "count" true "g_0" 0).target,
   typeDeclPTarget "t_0" [(some "x_0", .i32)] [.i32],
   (exportI32GlobalSeg "a\"b" false "g_1" (BitVec.ofInt 32 (-2147483648))).target,
   (i32GlobalSeg false "g_2" 7).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Tests
