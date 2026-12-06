module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # Token kinds of the rendered operator-tree module, and the open render/lex obligation

`treeKinds t e` models the token-kind sequence of the rendered `treeAst t e`. No theorem here
links the model to production code; `Task.renderLexTree` states that link. The model is:
```
type t_0 = fn(T, T) -> T;
#[export = "run"] fn f_0: t_0(x_0: T, x_1: T) -> T { <OpTree.kinds 0 e> ; }
```
followed by the end of file, where `T` is `i32` or `i64`.

`Task.renderLexTree t e` is the obligation these theorems leave open. It says the production
renderer prints `treeAst t e`, and the production lexer reads the printed text as tokens of
kinds `treeKinds t e`, at any locations. It is not proved here. `OpTreeModuleParse.Tests` checks
it on samples, and the theorems that need it take it as a hypothesis. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The value type name of an integer type. -/
def tyName : Silmaril.Wasm.IntType → String
  | .i32 => "i32"
  | .i64 => "i64"

/-- The modeled token kinds of the rendered `treeAst t e`, then the end of file. -/
def treeKinds (t : Silmaril.Wasm.IntType) (e : OpTree) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .ident (tyName t), .comma, .ident (tyName t),
    .rparen, .arrow, .ident (tyName t), .semi,
   .sharp, .lbracket, .ident "export", .equal, .string "run".toUTF8.toList, .rbracket,
   .fn, .ident (Convert.funcName 0), .colon, .ident "t_0", .lparen,
    .ident (Convert.localName 0), .colon, .ident (tyName t), .comma,
    .ident (Convert.localName 1), .colon, .ident (tyName t), .rparen, .arrow, .ident (tyName t),
    .lbrace] ++
  e.kinds 0 ++ [.semi, .rbrace, .eof]

/-- **Open obligation (renderer and lexer).** Production `Render.render` prints `treeAst t e`, and
production `lex` reads the text as tokens of kinds `treeKinds t e`. -/
def Task.renderLexTree (t : Silmaril.Wasm.IntType) (e : OpTree) : Prop :=
  ∃ s ts, Render.render (treeAst t e) = .ok s ∧ lex s.toUTF8 = .ok ts ∧
    ts.toList.map (·.tok) = treeKinds t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
