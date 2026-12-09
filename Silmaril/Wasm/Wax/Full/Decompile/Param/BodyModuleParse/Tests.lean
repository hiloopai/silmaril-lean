module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Two call statements, as the module text. -/
def callsText : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n" ++
  "    f(x, y);\n    g(z);\n}\n"

def callsSpec : List CallSpec := [("f", "x", ["y"]), ("g", "z", [])]

/-- The lexer produces exactly the `callStmtKinds` shape the theorem takes. -/
def lexCheck : Bool :=
  match lex callsText.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == stmtModKinds "i32" (callStmtKinds callsSpec)
  | .error _ => false

#guard lexCheck

/-- Production `parseString` reads the text back to `bodyModuleAst`, up to locations. -/
def parseCheck : Bool :=
  match parseString callsText with
  | .ok p => relocModule Loc.dummy p == bodyModuleAst .i32 (callsSpec.map callWax)
  | .error _ => false

#guard parseCheck

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Tests
