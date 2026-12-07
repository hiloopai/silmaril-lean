module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! Executable regression, text level: mixed named/unnamed parameters render as
`typeDeclPText`; a mixed module with such declarations at nonzero offsets renders and re-parses;
and the name condition rejects a keyword and an `n`-initial name. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

#guard typeDeclPText "t_0" [(some "x_0", .i32), (none, .i64)] [.i32] ==
  "type t_0 = fn(x_0: i32, i64) -> i32;\n"
#guard Render.field (typeDeclPTarget "t_2" [(none, .i32), (some "b", .i64)] [.i64, .i32]).desc ==
  .ok (typeDeclPText "t_2" [(none, .i32), (some "b", .i64)] [.i64, .i32])
#guard IdentOk "x_0" ':' && IdentOk "b" ':' && !IdentOk "fn" ':' && !IdentOk "n0" ':'

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   typeDeclPTarget "t_0" [(some "x_0", .i32), (none, .i64)] [.i32],
   (i32GlobalSeg false "g_0" 7).target,
   typeDeclPTarget "t_1" [(some "a", .f64)] [],
   typeDeclPTarget "t_2" [(none, .i32), (some "b", .i64), (some "c", .i32)] [.i64, .i32]]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Tests
