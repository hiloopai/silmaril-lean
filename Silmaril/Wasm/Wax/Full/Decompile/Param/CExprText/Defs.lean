module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs

/-! # The printed text of expressions composing operators and calls

`CExpr.text p e` is the text production `Render` prints for `e.wax` at precedence level `p`
(`p ≤ 13`):
* names and callee names verbatim;
* an operator as `a op b`, its operands at the operator's levels;
* a rotation as `a.rotl(b)`;
* parentheses exactly when the operator binds looser than `p`;
* a call as `f_j(a₁, a₂, …)`, its arguments at level `2` (`pAssign`) joined by `", "`;
* an empty call as `f_j()`;
* a literal as `LexInt.leafText`, and as a rotation receiver (level `14`) as `recvText`.

`eStmt e` is the expression as a `FnBodyRoundTrip.BodyStmt`:
* its text is `e.text 1` (`pStmt`);
* its kinds are `e.kinds 0`;
* its fuel is `64 * e.size + 8`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.LexInt

mutual
/-- The printed text at precedence level `p`. -/
def CExpr.text : Nat → CExpr → List Char
  | _, .var k => (Convert.localName k).toList
  | _, .fn j => (Convert.funcName j).toList
  | p, .bin o a b =>
    let body := if isRot o then
        a.text a.rlvl ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
      else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)
    if binLvl o < p then '(' :: (body ++ [')']) else body
  | _, .call j a as =>
    (Convert.funcName j).toList ++ '(' :: (a.text 2 ++ CExpr.tailText as ++ [')'])
  | _, .nil j => (Convert.funcName j).toList ++ ['(', ')']
  | p, .lit t b => if 13 < p then recvText t b else LexInt.leafText t p b

/-- The text of further arguments, each `", "` then the argument at level `2`. -/
def CExpr.tailText : List CExpr → List Char
  | [] => []
  | b :: r => ',' :: ' ' :: (b.text 2 ++ CExpr.tailText r)
end

/-- Whether `e.text p` ends in the digits of an unparenthesized literal. Such a text may not be
followed by `.`, since `5.` would lex as a float.

This describes `e.text p` only for `p ≤ 13`, the levels `CExprText.seg_c` assumes. At the receiver
level `14`, a literal's text is `recvText` (always parenthesized), which this function does not
consult. -/
def CExpr.endsLit : Nat → CExpr → Bool
  | p, .lit t b => !LexInt.leafParen t p b
  | p, .bin o _ b => if binLvl o < p then false else if isRot o then false
      else CExpr.endsLit (binLvl o + 1) b
  | _, _ => false

/-- An expression as a function-body statement. -/
def eStmt (e : CExpr) : FnBodyRoundTrip.BodyStmt := ⟨e.wax, e.text 1, e.kinds 0, 64 * e.size + 8⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
