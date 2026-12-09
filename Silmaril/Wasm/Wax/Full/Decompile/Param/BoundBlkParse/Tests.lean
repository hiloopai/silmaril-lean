module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs

/-! Executable check: a two-parameter module whose whole body is a bare block lexes to
`boundModKinds` and parses. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def src : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n  do i32 { x_0; };\n}\n"

def body : List Token := [.do_, .ident "i32", .lbrace, .ident "x_0", .semi, .rbrace, .semi]

#guard match lex src.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == boundModKinds .i32 body
  | .error _ => false

#guard match parseString src with
  | .ok p => p.length == 2
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Tests
