module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs

/-! Executable regression: the exported `i64` global renders as `exportI64GlobalText` (including
an escaped export name and the extreme literals), and a mixed module with exported `i32` and
`i64` globals at nonzero offsets renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

#guard Render.field (exportI64GlobalSeg "g" true "g_0" (BitVec.ofInt 64 (-5))).target.desc ==
  .ok "#[export = \"g\"]\nlet g_0: i64 = (-5 : i64);\n"
#guard Render.field (exportI64GlobalSeg "a\"b" false "g_1" 7).target.desc ==
  .ok (exportI64GlobalText "a\"b" false "g_1" 7)

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (exportI64GlobalSeg "big" true "g_0" (BitVec.ofInt 64 (-9223372036854775808))).target,
   typeDeclPTarget "t_0" [(some "x_0", .i64)] [.i64],
   (ExportGlobalRoundTrip.exportI32GlobalSeg "small" false "g_1" 3).target,
   (exportI64GlobalSeg "a\"b" false "g_2" (BitVec.ofNat 64 18446744073709551615)).target,
   (i64GlobalSeg false "g_3" 7).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Tests
