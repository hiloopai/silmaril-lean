module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs

@[expose] public section

/-! # The rendered text of a constant tree with direct calls

`KTree.text p c` models the text that production `Render.expr` prints for `KTree.wax c` at
precedence `p`. It is `CTree.text` (#8687) plus one node. A direct call `call j a b` prints as
`f_j(a, b)`, with both arguments at `Render.pAssign` and separated by `", "`. It is
parenthesized only above `Render.pPostfix`.

The lexer followers, kept explicit:
* `KTreeFollow p c ch`: `ch` is one of the expression followers (a space, `)`, `.`, `;`) or the
  argument separator `,`;
* **`.` only when the text does not end in the digit of an unparenthesized literal**
  (`ktreeEndsDigit`). The text `5.` would lex as a float.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The text of a constant tree with direct calls, printed at precedence `p`. -/
def KTree.text {t : Silmaril.Wasm.IntType} : Nat → KTree t → List Char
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
  | p, .call j a b =>
    let body := (Convert.funcName j).toList ++
      '(' :: (a.text Render.pAssign ++ ',' :: ' ' :: b.text Render.pAssign ++ [')'])
    if Render.pPostfix < p then '(' :: (body ++ [')']) else body

/-- Whether `KTree.text p c` ends in a digit of an unparenthesized literal. -/
def ktreeEndsDigit {t : Silmaril.Wasm.IntType} : Nat → KTree t → Bool
  | _, .param _ => false
  | p, .lit b => !leafParen t p b
  | p, .bin o _ b =>
    if binLvl o < p then false else if isRot o then false else ktreeEndsDigit (binLvl o + 1) b
  | _, .call _ _ _ => false

/-- The lexer follower: an expression follower or `,`, and `.` only after a text that does not
end in a literal digit. -/
def KTreeFollow {t : Silmaril.Wasm.IntType} (p : Nat) (c : KTree t) (ch : Char) : Prop :=
  (ExprFollow ch ∨ ch = ',') ∧ (ch = '.' → ktreeEndsDigit p c = false)

end Silmaril.Wasm.Wax.Full.Decompile.Param
