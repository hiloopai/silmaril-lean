module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

/-! # Executable regression tests: body-independent driver stages

These `#guard`s run production lowering-driver stages on `boundModuleAst t ws` for a non-trivial
body: a declared local `x_2`, a write `x_2 = x_0 + x_1` and a read `x_2`. They are executable
evidence on one sample, not proofs. The theorems are in `BoundLowerDriver.Thms` and hold for
every body.

* `expandSplices` returns the module unchanged, and `checkModule` succeeds.
* `collectEnv` succeeds and agrees with the empty-body module on its type names and globals. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def body : List (Instr Loc) :=
  [(DStmt.decl 2).wax .i32, (DStmt.set 2 (.bin .add (.param 0) (.param 1))).wax .i32,
   (DStmt.read 2).wax .i32]

#guard (match Lower.expandSplices (boundModuleAst .i32 body) with
  | .ok m => m == boundModuleAst .i32 body
  | .error _ => false)
#guard (match Lower.Check.checkModule (boundModuleAst .i32 body) with
  | .ok () => true
  | .error _ => false)
#guard (match Lower.collectEnv (boundModuleAst .i32 body),
    Lower.collectEnv (boundModuleAst .i32 []) with
  | .ok (ty, e), .ok (ty', e') =>
    ty.map (·.1) == ty'.map (·.1) && e.globals.isEmpty && e'.globals.isEmpty
  | _, _ => false)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverTests
