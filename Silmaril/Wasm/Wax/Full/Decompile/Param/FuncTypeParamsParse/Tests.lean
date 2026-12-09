module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs

/-! Executable checks: the renderer prints mixed named/unnamed parameters as `x: T` / `T`; and at
a nonzero offset production `lex` gives `typeDeclPToks` and production `parseString` gives
`typeDeclPTarget`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Tests

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

#guard Render.field (typeDeclPTarget "t_0" [(some "x_0", .i32), (none, .i64)] [.i32]).desc ==
  .ok "type t_0 = fn(x_0: i32, i64) -> i32;\n"

def src : String :=
  "import \"env\" fn f_0: t_0;\ntype t_0 = fn(x_0: i32, i64) -> i32;\n" ++
  "type t_1 = fn(a: f64);\ntype t_2 = fn(i32, b: i64, c: i32) -> (i64, i32);\n"

def decls : List (String × List PItem × List SType) :=
  [("t_0", [(some "x_0", .i32), (none, .i64)], [.i32]), ("t_1", [(some "a", .f64)], []),
   ("t_2", [(none, .i32), (some "b", .i64), (some "c", .i32)], [.i64, .i32])]

#guard match lex src.toUTF8 with
  | .ok ts => (ts.toList.map (·.tok)).drop 7 ==
      decls.flatMap (fun d => typeDeclPToks d.1 d.2.1 d.2.2) ++ [.eof]
  | .error _ => false

#guard match parseString src with
  | .ok p => (relocModule Loc.dummy p).drop 1 ==
      decls.map (fun d => typeDeclPTarget d.1 d.2.1 d.2.2)
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Tests
