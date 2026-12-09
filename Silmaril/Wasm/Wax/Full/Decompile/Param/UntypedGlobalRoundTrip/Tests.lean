module

import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Defs

/-! Executable regression: the untyped global renders as `untypedI32GlobalText`, and a mixed
module with untyped globals beside typed, exported and imported fields renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

#guard Render.field (untypedI32GlobalSeg true "g_0" (BitVec.ofInt 32 (-5))).target.desc ==
  .ok "let g_0 = -5;\n"
#guard Render.field (untypedI32GlobalSeg false "g_1" 7).target.desc ==
  .ok (untypedI32GlobalText false "g_1" 7)

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (untypedI32GlobalSeg true "g_0" (BitVec.ofInt 32 (-2147483648))).target,
   (i32GlobalSeg false "g_1" 7).target,
   (ExportGlobalI64RoundTrip.exportI64GlobalSeg "e" false "g_2" 3).target,
   (untypedI32GlobalSeg false "g_3" 2147483647).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Tests
