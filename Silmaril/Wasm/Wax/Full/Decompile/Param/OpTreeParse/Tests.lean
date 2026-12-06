module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Executable regression tests: lexing and parsing rendered operator trees

These `#guard`s run in the interpreter. They are not proofs. They link the renderer model
`OpTree.kinds` to production code on samples. The samples are complete enumerations: `allTrees os d`
is every tree of depth at most `d` whose nodes use operators from `os`, with every combination of
children. They are:

* all 62 trees of depth at most 1 over all fifteen operators, at `i32` and `i64`;
* all 590 trees of depth at most 2 over `-`, `*` and `.rotl`, at `i32`. These operators have
  three different precedence levels, one of them postfix.

For each sample they check two things:

* production `lex` of the rendered module yields the module's fixed tokens around exactly
  `OpTree.kinds 0 e`. This is the lexer obligation that `OpTreeParse.Thms` leaves open;
* production `parseString` of the rendered module is `treeAst t e` up to locations.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParseTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Every tree of depth at most `d` over the operators `os`. -/
def allTrees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | d + 1 => [.param 0, .param 1] ++ (os.flatMap fun o => (allTrees os d).flatMap fun a =>
      (allTrees os d).map fun b => OpTree.bin o a b)

def depth1 : List OpTree := allTrees ops 1
def depth2 : List OpTree := allTrees [.sub, .mul, .rotl] 2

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

#guard depth1.length == 62
#guard depth2.length == 590
#guard depth1.all (lexOk .i32)
#guard depth1.all (lexOk .i64)
#guard depth1.all (parseOk .i32)
#guard depth1.all (parseOk .i64)
#guard depth2.all (lexOk .i32)
#guard depth2.all (parseOk .i32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParseTests
