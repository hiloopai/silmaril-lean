module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! Executable regression, text level: zero, one and three results render as `typeDeclRText`,
and a mixed module with such declarations at nonzero offsets renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

#guard typeDeclRText "t_0" [.i32] [] == "type t_0 = fn(i32);\n"
#guard typeDeclRText "t_1" [] [.i64] == "type t_1 = fn() -> i64;\n"
#guard typeDeclRText "t_2" [.i32, .i64] [.i64, .i32, .f32] ==
  "type t_2 = fn(i32, i64) -> (i64, i32, f32);\n"
#guard Render.field (typeDeclRTarget "t_2" [.i32, .i64] [.i64, .i32, .f32]).desc ==
  .ok (typeDeclRText "t_2" [.i32, .i64] [.i64, .i32, .f32])

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   typeDeclRTarget "t_0" [.i32] [],
   (i32GlobalSeg false "g_0" 7).target,
   typeDeclRTarget "pair" [] [.i64, .i32],
   typeDeclRTarget "t_3" [.f64, .f32] [.i32, .i32, .i64]]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Tests
