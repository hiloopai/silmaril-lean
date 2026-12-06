module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Two recursive calls over the bound parameters, as module text. -/
def recText : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    f_0(x_0, x_1);\n    f_0(x_1, x_0);\n}\n"

def recSpec : List CallSpec := [recCall, ("f_0", "x_1", ["x_0"])]

#guard recCall == ("f_0", "x_0", ["x_1"])

/-- The lexer produces exactly the `boundModKinds` shape the theorem takes. -/
def lexCheck : Bool :=
  match lex recText.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == boundModKinds .i32 (callStmtKinds recSpec)
  | .error _ => false

#guard lexCheck

/-- Production `parseString` reads the text back to `boundModuleAst`, up to locations. -/
def parseCheck : Bool :=
  match parseString recText with
  | .ok p => relocModule Loc.dummy p == boundModuleAst .i32 (recSpec.map callWax)
  | .error _ => false

#guard parseCheck

/-- `let x_2: i64 = (x_0 + x_1) * x_0; return x_2;` under the bound parameters. -/
def letRetText : String :=
  "type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i64, x_1: i64) -> i64 {\n    let x_2: i64 = (x_0 + x_1) * x_0;\n" ++
  "    return x_2;\n}\n"

def letRetTree : OpTree := .bin .mul (.bin .add (.param 0) (.param 1)) (.param 0)

def letRetLex : Bool :=
  match lex letRetText.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == boundModKinds .i64 (letRetKinds .i64 letRetTree)
  | .error _ => false

#guard letRetLex

def letRetParse : Bool :=
  match parseString letRetText with
  | .ok p => relocModule Loc.dummy p == boundModuleAst .i64 (letRetWax .i64 letRetTree)
  | .error _ => false

#guard letRetParse

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Tests
