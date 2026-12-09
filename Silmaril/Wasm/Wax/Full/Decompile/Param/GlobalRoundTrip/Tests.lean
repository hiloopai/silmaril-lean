module

import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs

/-! Executable regression: a mixed definition and import module, including the most negative
`i32` literal, renders, re-parses, and agrees with the rendered field texts. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (i32GlobalSeg false "g_0" 7).target,
   (globalImportSeg "env".toUTF8.toList true "g_1" .i64).target,
   (i32GlobalSeg true "g_2" (BitVec.ofInt 32 (-2147483648))).target,
   (i32GlobalSeg true "g_3" 0).target]

#guard Render.field (i32GlobalSeg true "g_2" (BitVec.ofInt 32 (-5))).target.desc ==
  .ok "let g_2: i32 = -5;\n"
#guard Render.field (i32GlobalSeg true "g_2" (BitVec.ofInt 32 (-5))).target.desc ==
  .ok (i32GlobalText true "g_2" (BitVec.ofInt 32 (-5)))

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Tests
