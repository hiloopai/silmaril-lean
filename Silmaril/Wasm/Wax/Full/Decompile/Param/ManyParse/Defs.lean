module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Wax.Full.Token.Defs

@[expose] public section

/-! # Token kinds of the rendered arbitrary-length constant profile

`manyKinds fs` is the token-kind sequence of `manyConstText fs` (`ManyRender`): the type line,
then each function's field in order, then the end of file. Locations are not part of it. The
parser theorem (`ManyParse.Thms`) holds for any token array with these kinds, wherever its tokens
are located, and a lexer theorem only has to produce an array with these kinds.

For function `i` with export name `name` and literal `b`, the field is
```
#[export = "<name>"] fn f_i: t_0() -> i32 { <-?><digits>; }
```
The string token carries the UTF-8 bytes of `name`. The literal is `-` followed by the digits of
`|b.toInt|` when `b.toInt < 0`, and the digits of `b.toInt` otherwise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The token kinds of `type t_0 = fn() -> i32;`. -/
def typeKinds : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .rparen, .arrow, .ident "i32", .semi]

/-- The token kinds of function `i`'s field, with export name `name` and literal `b`. -/
def fieldKinds (i : Nat) (name : String) (b : BitVec 32) : List Token :=
  [.sharp, .lbracket, .ident "export", .equal, .string name.toUTF8.toList, .rbracket,
   .fn, .ident (Convert.funcName i), .colon, .ident "t_0", .lparen, .rparen, .arrow,
   .ident "i32", .lbrace] ++
  (if b.toInt < 0 then [.minus] else []) ++ [.int (toString b.toInt.natAbs), .semi, .rbrace]

/-- The token kinds of `manyConstText fs`, then the end of file. -/
def manyKinds (fs : List (String × BitVec 32)) : List Token :=
  typeKinds ++ (fs.zipIdx.flatMap fun (p, i) => fieldKinds i p.1 p.2) ++ [.eof]

end Silmaril.Wasm.Wax.Full.Decompile.Param
