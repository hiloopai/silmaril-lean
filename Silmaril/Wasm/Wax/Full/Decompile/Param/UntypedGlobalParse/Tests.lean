module

import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Defs

/-! Executable regression: production `parseString` reads untyped globals, with `i32` and `i64`
literal initializers and both mutabilities, to the segment targets up to locations. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def src : String :=
  "let g_0 = -5;\nconst g_1 = (-9223372036854775808 : i64);\nconst g_2 = 7;\n"

#guard match parseString src with
  | .ok p => relocModule Loc.dummy p ==
      [(untypedI32GlobalSeg true "g_0" (BitVec.ofInt 32 (-5))).target,
       (untypedI64GlobalSeg false "g_1" (BitVec.ofInt 64 (-9223372036854775808))).target,
       (untypedI32GlobalSeg false "g_2" 7).target]
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Tests
