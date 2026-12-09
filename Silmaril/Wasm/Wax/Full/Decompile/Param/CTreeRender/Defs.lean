module

public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # The rendered text of a constant method receiver

`recvText t b` is the text production `Render` prints for the constant `litWax t b` used as the
receiver of `.field` or `.method(…)`. It is always parenthesized:

* a non-negative `i32` literal `ds` becomes `(ds)`, using the parentheses `Render.desc` adds to an
  integer-literal receiver (#8674);
* a negative `i32` literal becomes `(-ds)`, already parenthesized at postfix level;
* an `i64` literal becomes `(±ds : i64)`, already parenthesized by its ascription.

It is stated with the lexer lane's `signedChars` and `leafText` (`LexInt.Lit.Defs`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The text of the constant `b` of type `t` as a `.field` / `.method` receiver. -/
def recvText : (t : Silmaril.Wasm.IntType) → BitVec t.width → List Char
  | .i32, b => '(' :: (signedChars b ++ [')'])
  | .i64, b => leafText .i64 Render.pPostfix b

end Silmaril.Wasm.Wax.Full.Decompile.Param
