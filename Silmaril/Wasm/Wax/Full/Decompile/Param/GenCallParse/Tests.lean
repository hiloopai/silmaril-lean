module

import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs

/-! Executable regression:
* production `lex` and `expr` read a nested call to its instruction, stopping at `;`;
* a module whose functions hold nested-call statements renders and re-parses with production
  `parseString` back to the same fields. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

/-- `f_1(x_0, f_2(x_1, f_0()), f_3(f_4(x_0)))`. -/
def g1 : GenCall :=
  .call 1 [.var 0, .call 2 [.var 1, .call 0 []], .call 3 [.call 4 [.var 0]]]

def readCall (g : GenCall) : Bool :=
  match lex (String.ofList g.text ++ ";").toUTF8 with
  | .error _ => false
  | .ok ts => match (Parse.expr ts 200 0 false).run 0 with
    | .ok ((x, _), j) => relocInstr Loc.dummy x == g.wax && j == g.kinds.length
    | .error _ => false

#guard String.ofList g1.text == "f_1(x_0, f_2(x_1, f_0()), f_3(f_4(x_0)))"
#guard readCall g1
#guard Render.stmts 1 [(cStmt g1).wax] == .ok ("    " ++ String.ofList g1.text ++ ";\n")

def mods : Module Loc :=
  [(fnSeg (some "run") "f_0" "t_0" .i32 (cStmt g1)
     [gStmt .i32 (.letTree 2 (.param 0)), cStmt (.call 5 []), bStmt .i32 (.blk (.local 1))]).target,
   (fnSeg none "f_1" "t_0" .i64 (cStmt (.call 0 [.call 1 [.var 1], .var 0])) []).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Tests
