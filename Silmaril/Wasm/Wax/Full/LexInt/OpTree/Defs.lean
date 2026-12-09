module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # The rendered text of an operator tree

`opText p e` is the text the production renderer prints for `OpTree.wax e` at precedence `p`
(`Render.expr`), as a list of scalars. It has the same shape as the token kinds
`OpTree.kinds p e`:

* a leaf is its parameter name `x_0` or `x_1`;
* an infix node is the left operand at `binLvl o`, a space, the operator's spelling
  (`binSpell o`), a space, and the right operand at `binLvl o + 1`;
* a rotation is the receiver at 13, `.rotl(` or `.rotr(`, the argument at 2, and `)`;
* the node is parenthesized exactly when `binLvl o < p`.

`LexInt.OpTree.Thms` proves that the renderer prints exactly this text, and that the production
lexer reads it as `OpTree.kinds p e` at any position, when it is followed by one of the four
scalars `ExprFollow` lists: a space, `)`, `.` or `;`. These are the followers that occur in this
tree template (inside a tree, and after its statement). This is not a claim about every Wax
expression or every rendered context.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The spelling of an infix operator (rotations are method calls and have none). -/
def binSpell : Silmaril.Wasm.IntBinOp → String
  | .add => "+" | .sub => "-" | .mul => "*"
  | .div .signed => "/s" | .div .unsigned => "/u"
  | .rem .signed => "%s" | .rem .unsigned => "%u"
  | .and => "&" | .or => "|" | .xor => "^"
  | .shl => "<<" | .shr .signed => ">>s" | .shr .unsigned => ">>u"
  | .rotl | .rotr => ""

/-- The rendered text of a tree at precedence `p`. -/
def opText : Nat → OpTree → List Char
  | _, .param k => (Decompile.Convert.localName k.val).toList
  | p, .bin o a b =>
    let body := if isRot o then
        opText 13 a ++ '.' :: (rotName o).toList ++ '(' :: opText 2 b ++ [')']
      else opText (binLvl o) a ++ ' ' :: (binSpell o).toList ++ ' ' :: opText (binLvl o + 1) b
    if binLvl o < p then '(' :: (body ++ [')']) else body

/-- The four followers proved for operator-tree text: a space, `)`, `.` or `;`. -/
def ExprFollow (c : Char) : Prop := c = ' ' ∨ c = ')' ∨ c = '.' ∨ c = ';'

end Silmaril.Wasm.Wax.Full.LexInt
