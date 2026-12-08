module

import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs

/-! Executable regression: production `Render.stmts` prints a generated statement as its text,
and a two-function module with mixed bodies renders and re-parses with production `parseString`
back to the same fields. The bodies mix calls, `let`, assignment, `return`, `BTree` and `if`
statements. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

def x0 : BTree := .local 0
def x1 : BTree := .local 1

#guard Render.stmts 1 [(gStmt .i32 (.call (1, 0, [1]))).wax] == .ok "    f_1(x_0, x_1);\n"
#guard Render.stmts 1 [(gStmt .i64 (.letTree 2 (.bin .add (.param 0) (.param 1)))).wax] ==
  .ok "    let x_2: i64 = x_0 + x_1;\n"

def mods : Module Loc :=
  [typeDeclPTarget "t_0" [(none, .i32), (none, .i32)] [.i32],
   (fnSeg (some "run") "f_0" "t_0" .i32 (gStmt .i32 (.call (1, 1, [0])))
     [gStmt .i32 (.letTree 2 (.bin .mul (.param 0) (.param 1))),
      gStmt .i32 (.setTree 2 (.param 1)), bStmt .i32 (.bin .rotl (.blk x0) x1),
      iStmt x0 x1 (.blk x0), gStmt .i32 (.retName 2)]).target,
   (fnSeg none "f_1" "t_0" .i64
     (gStmt .i64 (.retTree (.bin .sub (.param 1) (.param 0)))) []).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Tests
