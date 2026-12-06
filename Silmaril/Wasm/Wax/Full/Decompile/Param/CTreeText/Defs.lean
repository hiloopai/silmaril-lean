module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs

@[expose] public section

/-! # The rendered text of an operator tree with constant leaves

`CTree.text p c` models the text production `Render` prints for `CTree.wax c` at precedence `p`. It
extends the lexer lane's `LexInt.opText` with constant leaves:

* a constant leaf is `LexInt.leafText t p b`: signed digits, parenthesized when a negative `i32`
  sits above unary level, and the `i64` ascription;
* a constant receiver of a rotation is `recvText t b`, which is always parenthesized
  (`CTreeRender`). Any other receiver is its text at postfix level;
* everything else is as in `opText`: the infix levels and spellings (`binLvl`, `binSpell`),
  parentheses exactly when `binLvl o < p`, and the rotation argument at assignment level.

`CTreeText.Thms` proves that production render agrees with this model on every tree, and that the
model is `opText` on the constant-free trees. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The constant of a leaf, if it is one. -/
def CTree.lit? {t : Silmaril.Wasm.IntType} : CTree t → Option (BitVec t.width)
  | .lit b => some b
  | _ => none

/-- The rendered text of a constant tree at precedence `p`. -/
def CTree.text {t : Silmaril.Wasm.IntType} : Nat → CTree t → List Char
  | _, .param k => (Convert.localName k.val).toList
  | p, .lit b => leafText t p b
  | p, .bin o a b =>
    let recv := match a.lit? with
      | some c => recvText t c
      | none => a.text Render.pPostfix
    let body := if isRot o then
        recv ++ '.' :: (rotName o).toList ++ '(' :: b.text Render.pAssign ++ [')']
      else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)
    if binLvl o < p then '(' :: (body ++ [')']) else body

end Silmaril.Wasm.Wax.Full.Decompile.Param
