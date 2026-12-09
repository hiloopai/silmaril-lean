module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs

/-! Executable checks of the import round trip, including a module name whose bytes take the
escape branch, and the `IdentOk` side conditions on real names. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

def mods : Module Loc :=
  [(fnImportSeg "env".toUTF8.toList "f_0" "t_0").target,
   (globalImportSeg [34, 92, 200] true "g_0" .i32).target,
   (globalImportSeg "env".toUTF8.toList false "g_1" .f64).target]

#guard IdentOk "f_0" ':' && IdentOk "t_0" ';' && IdentOk "g_0" ':' && IdentOk "g_1" ':'
#guard !IdentOk "fn" ':' && !IdentOk "nop" ':'

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Tests
