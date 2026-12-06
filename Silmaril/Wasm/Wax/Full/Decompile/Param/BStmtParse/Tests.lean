module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Every supported statement form, in one bound body. -/
def mixedText : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
  "    let x_2: i32 = x_0 + x_1 * x_0;\n" ++
  "    x_2 = (x_0 - x_1) * x_1;\n" ++
  "    f_0(x_2, x_1);\n" ++
  "    x_0 & x_1;\n" ++
  "    return x_0 | x_1;\n" ++
  "    return x_2;\n}\n"

def p0 : OpTree := .param 0
def p1 : OpTree := .param 1

def mixed : List BStmt :=
  [.letTree "x_2" (.bin .add p0 (.bin .mul p1 p0)),
   .setTree "x_2" (.bin .mul (.bin .sub p0 p1) p1),
   .call ("f_0", "x_2", ["x_1"]),
   .tree (.bin .and p0 p1),
   .retTree (.bin .or p0 p1),
   .retName "x_2"]

/-- The lexer produces exactly the `bodyKinds` shape the theorem takes. -/
def lexCheck : Bool :=
  match lex mixedText.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == boundModKinds .i32 (bodyKinds .i32 mixed)
  | .error _ => false

#guard lexCheck

/-- Production `parseString` reads the text back to `boundModuleAst`, up to locations. -/
def parseCheck : Bool :=
  match parseString mixedText with
  | .ok p => relocModule Loc.dummy p == boundModuleAst .i32 (mixed.map (BStmt.wax .i32))
  | .error _ => false

#guard parseCheck

#guard bodyFuel mixed == 16 * 5 + 17

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Tests
