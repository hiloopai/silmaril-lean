module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs

/-! Executable regression:
* production `Render.field` prints function fields as `fnText`;
* multi-function modules render, re-parse with production `parseString`, and relocate back to
  the same fields.

The bodies have several statements: `BTree` statements with blocks and rotations, and `if`
statements. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

def x0 : BTree := .local 0
def x1 : BTree := .local 1

def body1 : List BodyStmt :=
  [iStmt x0 (.blk (.bin .mul x0 x1)) x1, bStmt .i32 (.bin .rotl (.blk x1) x0)]

#guard Render.field
    (fnSeg (some "run") "f_0" "t_0" .i32 (bStmt .i32 (.bin .add x0 x1)) []).target.desc ==
  .ok ("#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
    "    x_0 + x_1;\n}\n")
#guard Render.field (fnSeg none "g" "t_1" .i64 (bStmt .i64 x0) [bStmt .i64 x1]).target.desc
  == .ok (fnText none "g" "t_1" .i64 (bStmt .i64 x0) [bStmt .i64 x1])

def mods : Module Loc :=
  [typeDeclPTarget "t_0" [(none, .i32), (none, .i32)] [.i32],
   (fnImportSeg "env".toUTF8.toList "h" "t_0").target,
   (fnSeg (some "a\"b") "f_0" "t_0" .i32 (bStmt .i32 (.bin .add x0 x1)) body1).target,
   (fnSeg none "f_1" "t_1" .i64 (bStmt .i64 (.blk (.bin .sub (.blk x0) x1))) []).target]

#guard match Render.render mods with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == mods
    | .error _ => false
  | .error _ => false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Tests
