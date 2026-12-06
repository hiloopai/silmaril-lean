module

public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs

@[expose] public section

/-! # Token kinds of the rendered constant-tree module

`ctreeModKinds t c` is the proof-free token model of the module text `Decompile.Param.ctreeText t c`
(#8691). It has the same fixed module tokens as `Decompile.Param.treeKinds` (#8649), around the body
kinds `ctreeKinds Render.pStmt c`:
```
type t_0 = fn(T, T) -> T;
#[export = "run"] fn f_0: t_0(x_0: T, x_1: T) -> T { <ctreeKinds pStmt c> ; }
```
followed by the end of file. `LexInt.CTreeModule.Thms` proves production `lex` reads the module
text as these kinds, and that the model is `treeKinds` on the constant-free trees.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The token kinds of the constant-tree module, then the end of file. -/
def ctreeModKinds (t : Silmaril.Wasm.IntType) (c : CTree t) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .ident (tyName t), .comma, .ident (tyName t),
    .rparen, .arrow, .ident (tyName t), .semi,
   .sharp, .lbracket, .ident "export", .equal, .string "run".toUTF8.toList, .rbracket,
   .fn, .ident (Decompile.Convert.funcName 0), .colon, .ident "t_0", .lparen,
    .ident (Decompile.Convert.localName 0), .colon, .ident (tyName t), .comma,
    .ident (Decompile.Convert.localName 1), .colon, .ident (tyName t), .rparen, .arrow,
    .ident (tyName t), .lbrace] ++
  ctreeKinds Render.pStmt c ++ [.semi, .rbrace, .eof]

end Silmaril.Wasm.Wax.Full.LexInt
