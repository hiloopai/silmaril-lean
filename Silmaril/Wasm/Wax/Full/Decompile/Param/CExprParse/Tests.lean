module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Defs

/-! Executable regression: production `lex` of a hand-written expression gives exactly
`e.kinds 0`, and production `expr` reads it to `e.wax`, stopping before `;`. The expression mixes
calls inside operators, operators inside call arguments, a rotation whose argument is a call,
and nesting. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def x0 : CExpr := .var 0
def x1 : CExpr := .var 1

/-- `f_1(x_0 + x_1 * f_2(x_1), x_0.rotl(f_3(x_0))) - f_4((x_1 - x_0) * x_1)`. -/
def e1 : CExpr :=
  .bin .sub (.call 1 (.bin .add x0 (.bin .mul x1 (.call 2 x1 []))) [.bin .rotl x0 (.call 3 x0 [])])
    (.call 4 (.bin .mul (.bin .sub x1 x0) x1) [])

def src : String :=
  "f_1(x_0 + x_1 * f_2(x_1), x_0.rotl(f_3(x_0))) - f_4((x_1 - x_0) * x_1);"

/-- `f_5() + f_6(f_7(), x_0).rotl(f_8()) * f_9()`. -/
def e2 : CExpr :=
  .bin .add (.nil 5) (.bin .mul (.bin .rotl (.call 6 (.nil 7) [x0]) (.nil 8)) (.nil 9))

def src2 : String := "f_5() + f_6(f_7(), x_0).rotl(f_8()) * f_9();"

#guard match lex src2.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == e2.kinds 0 ++ [.semi, .eof]
  | .error _ => false

#guard match lex src2.toUTF8 with
  | .error _ => false
  | .ok ts => match (Parse.expr ts 400 0 false).run 0 with
    | .ok ((x, _), j) => relocInstr Loc.dummy x == e2.wax && j == (e2.kinds 0).length
    | .error _ => false

#guard match lex src.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == e1.kinds 0 ++ [.semi, .eof]
  | .error _ => false

#guard match lex src.toUTF8 with
  | .error _ => false
  | .ok ts => match (Parse.expr ts 400 0 false).run 0 with
    | .ok ((x, _), j) => relocInstr Loc.dummy x == e1.wax && j == (e1.kinds 0).length
    | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Tests
