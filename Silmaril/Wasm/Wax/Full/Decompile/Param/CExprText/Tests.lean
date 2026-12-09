module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs

/-! Executable regression:
* production `Render.expr` prints a composed expression as `CExpr.text`;
* a module whose functions hold composed-expression statements renders, then re-parses with
  production `parseString` and with production `parseBytes` on the UTF-8, back to the same
  fields. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

def x0 : CExpr := .var 0
def x1 : CExpr := .var 1

/-- `f_1(x_0 + x_1 * f_2(x_1), x_0.rotl(f_3(x_0))) - f_4((x_1 - x_0) * x_1)`. -/
def e1 : CExpr :=
  .bin .sub (.call 1 (.bin .add x0 (.bin .mul x1 (.call 2 x1 []))) [.bin .rotl x0 (.call 3 x0 [])])
    (.call 4 (.bin .mul (.bin .sub x1 x0) x1) [])

#guard Render.expr 1 1 e1.wax ==
  .ok "f_1(x_0 + x_1 * f_2(x_1), x_0.rotl(f_3(x_0))) - f_4((x_1 - x_0) * x_1)"
#guard Render.expr 1 1 e1.wax == .ok (String.ofList (e1.text 1))

/-- Empty calls as leaves: `f_5() + f_6(f_7(), x_0).rotl(f_8()) * f_9()`. -/
def e2 : CExpr :=
  .bin .add (.nil 5) (.bin .mul (.bin .rotl (.call 6 (.nil 7) [x0]) (.nil 8)) (.nil 9))

#guard Render.expr 1 1 e2.wax == .ok "f_5() + f_6(f_7(), x_0).rotl(f_8()) * f_9()"
#guard Render.expr 1 1 e2.wax == .ok (String.ofList (e2.text 1))

/-- Literals as operands, arguments and receivers. -/
def e3 : CExpr :=
  .bin .sub (.bin .rotl (.lit .i32 5) (.call 1 (.lit .i32 (-3)) [.lit .i64 7]))
    (.bin .mul x0 (.lit .i32 (-2)))

#guard Render.expr 1 1 e3.wax == .ok (String.ofList (e3.text 1))

def mods : Module Loc :=
  [(fnSeg (some "run") "f_0" "t_0" .i32 (eStmt e1)
     [eStmt (.bin .mul (.bin .add x0 x1) (.call 5 x0 [x1, .fn 2])), eStmt e2, eStmt (.nil 3),
      eStmt (.bin .sub (.nil 4) (.bin .rotl (.nil 1) x0)), eStmt e3, eStmt (.lit .i32 0x80000000),
      eStmt (.bin .add (.lit .i64 (-1)) (.call 2 (.lit .i32 7) [])),
      gStmt .i32 (.retName 0)]).target,
   (fnSeg none "f_1" "t_0" .i64 (eStmt (.call 0 (.bin .rotr x1 x0) [])) []).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

#guard match Render.render mods with
  | .ok s => match parseBytes s.toUTF8 with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Tests
