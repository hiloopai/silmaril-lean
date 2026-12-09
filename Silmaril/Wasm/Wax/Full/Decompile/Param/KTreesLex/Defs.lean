module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs

@[expose] public section

/-! # Token kinds of a rendered module of constant-tree functions with direct calls

The token model of `ktreesText fs` (`KTreesRender.Defs`):
* `ktypeKinds t`: `type t_k = fn(T, T) -> T;`;
* `kfieldKinds i f name`: `#[export = "…"] fn f_i: t_k(x_0: T, x_1: T) -> T {`, then the body's
  `ktreeKinds pStmt f.2` (#9104), then `;` and `}`. The export name is one string token carrying
  the name's UTF-8 bytes;
* `ktreesKinds fs`: both type lines, every field in order, then the end of file.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The token kinds of the type field of width `t`. -/
def ktypeKinds (t : Silmaril.Wasm.IntType) : List Token :=
  [.type_, .ident (Convert.typeName (tyNum t)), .equal, .fn, .lparen, .ident (tyName t), .comma,
    .ident (tyName t), .rparen, .arrow, .ident (tyName t), .semi]

/-- The token kinds of function `i`'s field. -/
def kfieldKinds (i : Nat) (f : KFn) (name : String) : List Token :=
  [.sharp, .lbracket, .ident "export", .equal, .string name.toUTF8.toList, .rbracket,
    .fn, .ident (Convert.funcName i), .colon, .ident (Convert.typeName (tyNum f.1)), .lparen,
    .ident "x_0", .colon, .ident (tyName f.1), .comma, .ident "x_1", .colon, .ident (tyName f.1),
    .rparen, .arrow, .ident (tyName f.1), .lbrace] ++
  ktreeKinds Render.pStmt f.2 ++ [.semi, .rbrace]

/-- The token kinds of `ktreesText fs`, then the end of file. -/
def ktreesKinds (fs : List (String × KFn)) : List Token :=
  ktypeKinds .i32 ++ ktypeKinds .i64 ++
    (fs.zipIdx.flatMap fun (p, i) => kfieldKinds i p.2 p.1) ++ [.eof]

end Silmaril.Wasm.Wax.Full.Decompile.Param
