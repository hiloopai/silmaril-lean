module

import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs

/-! Executable regression: a module with a type declaration, a function import, an exported
global, and two functions whose bodies mix all six supported statement families. It renders,
then re-parses with production `parseString` and with `parseBytes` on its UTF-8, back to the
same fields. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt

def b0 : BTree := .local 0
def b1 : BTree := .local 1

def mods : Module Loc :=
  [FuncTypeParamsParse.typeDeclPTarget "t_0" [(none, .i32), (none, .i32)] [.i32],
   (ImportFieldParse.fnImportSeg "env".toUTF8.toList "f_9" "t_0").target,
   (ExportGlobalRoundTrip.exportI32GlobalSeg "g" true "g_0" 7).target,
   (fnSeg (some "run") "f_0" "t_0" .i32 (bStmt .i32 (.bin .rotl (.blk b0) b1))
     [iStmt b0 (.blk b1) b0, gStmt .i32 (.letTree 2 (.param 1)),
      cStmt (.call 1 [.var 0, .call 2 []]),
      eStmt (.bin .add (.call 1 (.var 0) []) (.var 1)),
      eStmt (.bin .mul (.nil 2) (.call 1 (.nil 3) [])),
      eStmt (.bin .add (.lit .i32 0xFFFFFFFF)
        (.call 1 (.lit .i64 5) [.bin .rotr (.lit .i32 9) (.var 0)])),
      ctStmt .i32 (.bin .add (.lit 0xFFFFFFFF) (.bin .rotl (.lit 7) (.param 1))),
      ctStmt .i32 (.lit 0x80000000)]).target,
   (fnSeg none "f_1" "t_0" .i64 (cStmt (.call 0 [.var 1, .var 0]))
     [ctStmt .i64 (.bin .mul (.param 0) (.lit 0xFFFFFFFFFFFFFFFF)),
      ctStmt .i64 (.bin (.shr .unsigned) (.lit 42) (.param 1))]).target]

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

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Tests
