module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs

@[expose] public section

/-! # Token kinds of a rendered operator tree with constant leaves

The proof-free token model for the shared text model `Decompile.Param.CTree.text` (#8687). It has
the same shape as the text:

* a parameter is `.ident x_k`;
* a constant leaf is `LexInt.leafKinds t p b`;
* a constant rotation receiver is `recvKinds t b`. That is `.lparen`, the sign and digits, and
  `.rparen` at `i32`, and the ascription kinds at `i64`. Any other receiver is its kinds at
  postfix level;
* everything else is as in `OpTree.kinds`.

`ctreeEndsDigit p c` says whether the text ends in a digit of an unparenthesized literal. Only
then may the text not be followed by `.`, because `5.` would lex as a float. `CTreeFollow`
is the follower condition of the lexer theorem: one of the four expression followers
(`ExprFollow`: a space, `)`, `.`, `;`), and `.` only when the text does not end in such a digit.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The token kinds of a constant used as a `.method` receiver (`recvText`). -/
def recvKinds : (t : Silmaril.Wasm.IntType) → BitVec t.width → List Token
  | .i32, b => .lparen :: (signedKinds b ++ [.rparen])
  | .i64, b => leafKinds .i64 Render.pPostfix b

/-- The token kinds of `CTree.text p c`. -/
def ctreeKinds {t : Silmaril.Wasm.IntType} : Nat → CTree t → List Token
  | _, .param k => [.ident (Decompile.Convert.localName k.val)]
  | p, .lit b => leafKinds t p b
  | p, .bin o a b =>
    let recv := match a.lit? with
      | some c => recvKinds t c
      | none => ctreeKinds Render.pPostfix a
    let body := if isRot o then
        recv ++ [.dot, .ident (rotName o), .lparen] ++ ctreeKinds Render.pAssign b ++ [.rparen]
      else ctreeKinds (binLvl o) a ++ binTok o :: ctreeKinds (binLvl o + 1) b
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body

/-- Whether `CTree.text p c` ends in a digit of an unparenthesized literal. -/
def ctreeEndsDigit {t : Silmaril.Wasm.IntType} : Nat → CTree t → Bool
  | _, .param _ => false
  | p, .lit b => !leafParen t p b
  | p, .bin o _ b =>
    if binLvl o < p then false else if isRot o then false else ctreeEndsDigit (binLvl o + 1) b

/-- The follower condition: an expression follower, and `.` only after a text that does not end
in a literal digit. -/
def CTreeFollow {t : Silmaril.Wasm.IntType} (p : Nat) (c : CTree t) (ch : Char) : Prop :=
  ExprFollow ch ∧ (ch = '.' → ctreeEndsDigit p c = false)

end Silmaril.Wasm.Wax.Full.LexInt
