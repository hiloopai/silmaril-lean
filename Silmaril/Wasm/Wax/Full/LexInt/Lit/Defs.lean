module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs

@[expose] public section

/-! # The rendered text and token kinds of a constant leaf

`litWax t b` (`Decompile.Param.CTree`) is the decompiler's expression for the constant `b` of
type `t`: the decimal digits `litDigits b` of `|b.toInt|`, under a unary minus when `b.toInt < 0`,
and at `i64` inside the ascription `(… : i64)`. Printed by the production renderer at precedence
`p` (`LexInt.Lit.Thms.render_litWax`), it is `leafText t p b`:

* `i32`, not negative: the digits;
* `i32`, negative: `-` then the digits, parenthesized when `p > 12` (the postfix level);
* `i64`: `(`, an optional `-`, the digits, ` : i64)`, at every precedence.

`leafKinds t p b` is the expected token kinds: `.int` of the digits, `.minus` for the sign, and
`.lparen`, `.colon`, `.ident "i64"`, `.rparen` around it as the text has them.

`LeafFollow t p b c` is the follower condition the lexer theorem assumes: one of the four
expression followers (`ExprFollow`: a space, `)`, `.`, `;`), and `.` only when the literal is
parenthesized (`leafParen`). An unparenthesized literal followed by `.` is excluded on purpose,
because of a bare-text lexer counterexample: production `lex` reads the text `5.rotl` as the
float `5.` followed by `rotl`. This concerns the standalone leaf text only. Whether a method
receiver is printed with extra parentheses is decided by the surrounding `structGet` rendering,
not by `Render.expr` of the leaf, and is not stated here.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The decimal digits of the magnitude of the signed value. -/
def litDigits {w : Nat} (b : BitVec w) : String := toString b.toInt.natAbs

/-- Whether the signed value is negative. -/
def litNeg {w : Nat} (b : BitVec w) : Bool := decide (b.toInt < 0)

/-- Whether the rendered literal is parenthesized. -/
def leafParen : (t : Silmaril.Wasm.IntType) → Nat → BitVec t.width → Bool
  | .i32, p, b => litNeg b && decide (12 < p)
  | .i64, _, _ => true

/-- The sign and digits. -/
def signedChars {w : Nat} (b : BitVec w) : List Char :=
  (if litNeg b then ['-'] else []) ++ (litDigits b).toList

/-- The rendered text of a constant leaf at precedence `p`. -/
def leafText : (t : Silmaril.Wasm.IntType) → Nat → BitVec t.width → List Char
  | .i32, p, b => if leafParen .i32 p b then '(' :: (signedChars b ++ [')']) else signedChars b
  | .i64, _, b => '(' :: (signedChars b ++ " : i64)".toList)

/-- The token kinds of the sign and digits. -/
def signedKinds {w : Nat} (b : BitVec w) : List Token :=
  (if litNeg b then [.minus] else []) ++ [.int (litDigits b)]

/-- The expected token kinds of a constant leaf at precedence `p`. -/
def leafKinds : (t : Silmaril.Wasm.IntType) → Nat → BitVec t.width → List Token
  | .i32, p, b =>
    if leafParen .i32 p b then .lparen :: (signedKinds b ++ [.rparen]) else signedKinds b
  | .i64, _, b => .lparen :: (signedKinds b ++ [.colon, .ident "i64", .rparen])

/-- The follower condition: an expression follower, and `.` only after a parenthesized literal. -/
def LeafFollow (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) (c : Char) : Prop :=
  ExprFollow c ∧ (c = '.' → leafParen t p b = true)

end Silmaril.Wasm.Wax.Full.LexInt
