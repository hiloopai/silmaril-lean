module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

def p0 : OpTree := .param 0
def p1 : OpTree := .param 1

/-- Every generated form, including a rotation and a call with several arguments. -/
def gs : List GStmt :=
  [.setTree 2 (.bin .mul (.bin .sub p0 p1) p1), .call (0, 2, [1, 0]), .tree (.bin .rotl p0 p1),
   .retTree (.bin .shl (.bin .add p0 p1) p1), .retName 2]

def g0 : GStmt := .letTree 2 (.bin .add p0 (.bin .mul p1 p0))

def ast : Module Loc := boundModuleAst .i64 ((g0 :: gs).map fun s => (s.toB).wax .i64)

-- Production render prints `gModText`.
#guard Render.render ast == .ok (gModText .i64 g0 gs)

-- Production lex reads it as exactly the `BStmt.kinds` interface.
#guard match lex (gModText .i64 g0 gs).toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == boundModKinds .i64 (bodyKinds .i64 ((g0 :: gs).map GStmt.toB))
  | .error _ => false

-- Production `parseString` reads it back, up to locations.
#guard match parseString (gModText .i64 g0 gs) with
  | .ok p => relocModule Loc.dummy p == ast
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Tests
