module

import Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! Executable regression: the type line renders as `typeI32Text`, and a module with the type
line in the middle (not only at offset 0) renders and re-parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

#guard Render.field typeI32Target.desc == .ok typeI32Text

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_9" "t_0").target,
   typeI32Target,
   (i32GlobalSeg false "g_0" 7).target,
   (constFnSeg 0 "run" (BitVec.ofInt 32 (-1))).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Tests
