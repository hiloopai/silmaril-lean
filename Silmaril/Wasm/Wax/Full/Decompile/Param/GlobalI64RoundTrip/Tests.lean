module

import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! Executable regression: `i64` globals, including the most negative literal, mixed with `i32`
globals and imports, render and re-parse. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (i64GlobalSeg false "g_0" 7).target,
   (i32GlobalSeg true "g_1" (BitVec.ofInt 32 (-3))).target,
   (i64GlobalSeg true "g_2" (BitVec.ofInt 64 (-9223372036854775808))).target]

#guard Render.field (i64GlobalSeg true "g_2" (BitVec.ofInt 64 (-5))).target.desc ==
  .ok "let g_2: i64 = (-5 : i64);\n"

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Tests
