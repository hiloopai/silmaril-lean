module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Defs

/-! Executable checks: declarations with 0, 1 and 3 mixed integer parameters, at a nonzero
offset (after an import), lex to `typeDeclToks` and parse to `typeDeclTarget`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Tests

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

def src : String :=
  "import \"env\" fn f_0: t_0;\ntype t_0 = fn() -> i32;\ntype t_1 = fn(i64) -> i32;\n" ++
  "type t_2 = fn(i32, i64, i32) -> i64;\n"

#guard match lex src.toUTF8 with
  | .ok ts => (ts.toList.map (·.tok)).drop 7 ==
      typeDeclToks "t_0" [] .i32 ++ typeDeclToks "t_1" [.i64] .i32 ++
        typeDeclToks "t_2" [.i32, .i64, .i32] .i64 ++ [.eof]
  | .error _ => false

#guard match parseString src with
  | .ok p => (relocModule Loc.dummy p).drop 1 ==
      [typeDeclTarget "t_0" [] .i32, typeDeclTarget "t_1" [.i64] .i32,
       typeDeclTarget "t_2" [.i32, .i64, .i32] .i64]
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Tests
