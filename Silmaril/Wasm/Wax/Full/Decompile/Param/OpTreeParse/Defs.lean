module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

/-! # A renderer model: token kinds of an operator tree

`OpTree.kinds p e` is a model of the token-kind sequence that the production renderer
(`Render.desc`) prints for `OpTree.wax e` at precedence `p`. It is a model only. No theorem here
links it to production `render` or `lex`; `OpTreeParse.Tests` checks the link on samples. The
model follows the renderer's rules:

* an infix operator `o` has level `binLvl o`: `|` 5, `^` 6, `&` 7, shifts 8, `+ -` 9, and
  `* /s /u %s %u` 10;
* the left operand is printed at level `binLvl o` and the right one at `binLvl o + 1`;
* the expression is parenthesized exactly when `binLvl o < p`;
* a rotation is the method call `a.rotl(b)` or `a.rotr(b)`, at postfix level 13. Its receiver is
  printed at 13 and its argument at the renderer's argument level 2.

`Stops p u` describes the tokens that may follow an expression parsed at minimum level `p`: a
closing token (`;`, `)`, `]`, `}`, `,`) or a binary operator of level below `p`.

These definitions are proof-free. The parser theorem is in `OpTreeParse.Thms`. Linking the model
to production code is a separate obligation: render followed by `lex` must yield these kinds. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse

/-- Precedence level of an operator, as the renderer and the parser use it. -/
def binLvl : Silmaril.Wasm.IntBinOp → Nat
  | .add | .sub => 9
  | .mul | .div _ | .rem _ => 10
  | .shl | .shr _ => 8
  | .and => 7 | .xor => 6 | .or => 5
  | .rotl | .rotr => 13

/-- Operator token. Rotations are written as method calls and use `.dot`. -/
def binTok : Silmaril.Wasm.IntBinOp → Token
  | .add => .plus | .sub => .minus | .mul => .star
  | .div .signed => .slashs | .div .unsigned => .slashu
  | .rem .signed => .percents | .rem .unsigned => .percentu
  | .and => .ampersand | .or => .pipe | .xor => .caret
  | .shl => .shl | .shr .signed => .shrs | .shr .unsigned => .shru
  | .rotl | .rotr => .dot

/-- Whether an operator is a rotation, written as a method call. -/
def isRot : Silmaril.Wasm.IntBinOp → Bool
  | .rotl | .rotr => true
  | _ => false

/-- The method name of a rotation. -/
def rotName (o : Silmaril.Wasm.IntBinOp) : String := if o == .rotl then "rotl" else "rotr"

/-- Token kinds of a tree printed at precedence `p`. -/
def OpTree.kinds : Nat → OpTree → List Token
  | _, .param k => [.ident (Convert.localName k.val)]
  | p, .bin o a b =>
    let body := if isRot o then
        a.kinds 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
      else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body


/-- The number of nodes and leaves of a tree. -/
def OpTree.size : OpTree → Nat
  | .param _ => 1
  | .bin _ a b => a.size + b.size + 1


/-- A token that ends an expression parsed at minimum level `p`. -/
def Stops (p : Nat) (u : Token) : Prop :=
  u ∈ [.semi, .rparen, .rbracket, .rbrace, .comma] ∨ ∃ q b, binOpOf? u = some (q, b) ∧ q < p

end Silmaril.Wasm.Wax.Full.Decompile.Param
