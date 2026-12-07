module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Defs

/-! Executable checks: the renderer's spelling of zero, one, two and three results; and, at a
nonzero offset (after an import), production `lex` gives `typeDeclRToks` and production
`parseString` gives `typeDeclRTarget`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Tests

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

-- The renderer's spelling.
#guard Render.field (typeDeclRTarget "t_0" [.i32] []).desc == .ok "type t_0 = fn(i32);\n"
#guard Render.field (typeDeclRTarget "t_1" [] [.i64, .i32]).desc ==
  .ok "type t_1 = fn() -> (i64, i32);\n"

def src : String :=
  "import \"env\" fn f_0: t_0;\ntype t_0 = fn(i32);\ntype t_1 = fn() -> i64;\n" ++
  "type t_2 = fn(i32, i64) -> (i64, i32);\ntype t_3 = fn(f64) -> (i32, i32, f32);\n"

def decls : List (String × List SType × List SType) :=
  [("t_0", [.i32], []), ("t_1", [], [.i64]), ("t_2", [.i32, .i64], [.i64, .i32]),
   ("t_3", [.f64], [.i32, .i32, .f32])]

#guard match lex src.toUTF8 with
  | .ok ts => (ts.toList.map (·.tok)).drop 7 ==
      decls.flatMap (fun d => typeDeclRToks d.1 d.2.1 d.2.2) ++ [.eof]
  | .error _ => false

#guard match parseString src with
  | .ok p => (relocModule Loc.dummy p).drop 1 ==
      decls.map (fun d => typeDeclRTarget d.1 d.2.1 d.2.2)
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Tests
