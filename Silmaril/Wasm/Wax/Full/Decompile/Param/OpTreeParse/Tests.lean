module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Executable regression tests: lexing and parsing rendered operator trees

These `#guard`s run in the interpreter. They are not proofs. They cover every tree of depth at
most 1 over all fifteen operators, and every tree of depth at most 2 over four operators from
different precedence classes (`-`, `*`, `>>u`, `.rotl`), at `i32` and `i64`. For each they check
two things:

* production `lex` of the rendered module yields the module's fixed tokens around exactly
  `OpTree.kinds 0 e`. This is the lexer obligation that `OpTreeParse.Thms` leaves open;
* production `parseString` of the rendered module is `treeAst t e` up to locations. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParseTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

def trees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | n + 1 => trees os n ++ (os.flatMap fun o => (trees os n).flatMap fun a =>
      [OpTree.bin o a (.param 1), OpTree.bin o (.param 0) a])

def sample : List OpTree :=
  trees ops 1 ++ trees [.sub, .mul, .shr .unsigned, .rotl] 2

def tyTok : Silmaril.Wasm.IntType → Token
  | .i32 => .ident "i32"
  | .i64 => .ident "i64"

/-- The token kinds of the rendered module around the body expression. -/
def moduleKinds (t : Silmaril.Wasm.IntType) (e : OpTree) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, tyTok t, .comma, tyTok t, .rparen, .arrow, tyTok t,
   .semi, .sharp, .lbracket, .ident "export", .equal, .string "run".toUTF8.toList, .rbracket, .fn,
   .ident "f_0", .colon, .ident "t_0", .lparen, .ident "x_0", .colon, tyTok t, .comma,
   .ident "x_1", .colon, tyTok t, .rparen, .arrow, tyTok t, .lbrace] ++
  e.kinds 0 ++ [.semi, .rbrace, .eof]

def lexOk (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Render.render (treeAst t e) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == moduleKinds t e
    | .error _ => false
  | .error _ => false

def parseOk (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Render.render (treeAst t e) with
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == treeAst t e
    | .error _ => false
  | .error _ => false

#guard sample.length == 62 + 162
#guard sample.all (lexOk .i32)
#guard sample.all (lexOk .i64)
#guard sample.all (parseOk .i32)
#guard sample.all (parseOk .i64)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParseTests
