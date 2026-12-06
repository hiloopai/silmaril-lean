module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Defs

/-! # Executable regression tests: the type section on numeric signatures

These `#guard`s run in the interpreter. They are executable evidence only; the theorems are in
`NumSig.Thms`. On a list with all four numeric types, an empty parameter list and a duplicate:

* production `defaultCheckers.types?` returns `sigs.map sigDef`;
* production `funcOfDef?` on each definition returns its parameters and result.

One guard checks that the comparison distinguishes signatures. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumSigTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param

def sigs : List NumSig :=
  [([.int .i32, .int .i64, .float .f64], .int .i64), ([], .float .f32),
   ([.float .f32, .int .i32], .float .f64), ([.int .i32, .int .i64, .float .f64], .int .i64)]

#guard defaultCheckers.types? {} (sigs.map sigRec) == some (sigs.map sigDef)
#guard sigs.all fun s => funcOfDef? (sigDef s) == some (nums s.1, nums [s.2])
#guard !(defaultCheckers.types? {} ((sigs.take 1).map sigRec) == some ((sigs.drop 1 |>.take 1).map sigDef))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumSigTests
