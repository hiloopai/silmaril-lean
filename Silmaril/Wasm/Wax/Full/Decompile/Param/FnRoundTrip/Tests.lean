module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs

/-! Executable regression: a module mixing an import, constant globals and exported constant
functions (one with an escaped export name and a negative body) renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_9" "t_0").target,
   (i32GlobalSeg false "g_0" 7).target,
   (constFnSeg 0 "run" 42).target,
   (i64GlobalSeg true "g_1" (BitVec.ofInt 64 (-1))).target,
   (constFnSeg 1 "a\"b" (BitVec.ofInt 32 (-2147483648))).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.Tests
