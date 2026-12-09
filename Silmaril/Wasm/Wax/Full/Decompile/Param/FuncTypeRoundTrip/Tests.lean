module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! Executable regression, text level: declarations with 0, 1 and 3 parameters render as
`typeDeclText`, and a mixed module with them at nonzero offsets renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

#guard Render.field (typeDeclTarget "t_2" [.i32, .i64, .i32] .i64).desc ==
  .ok "type t_2 = fn(i32, i64, i32) -> i64;\n"
#guard typeDeclText "t_2" [.i32, .i64, .i32] .i64 == "type t_2 = fn(i32, i64, i32) -> i64;\n"
#guard IdentOk "t_2" ' ' && IdentOk "binop" ' '

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_1").target,
   typeDeclTarget "t_1" [] .i32,
   (i32GlobalSeg false "g_0" 7).target,
   typeDeclTarget "binop" [.i64, .i64] .i64,
   typeDeclTarget "t_3" [.i32] .f64]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Tests
