module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Defs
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
* an empty call as `f_j()`.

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
        a.text 13 ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
      else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)
    if binLvl o < p then '(' :: (body ++ [')']) else body
  | _, .call j a as =>
    (Convert.funcName j).toList ++ '(' :: (a.text 2 ++ CExpr.tailText as ++ [')'])
  | _, .nil j => (Convert.funcName j).toList ++ ['(', ')']

/-- The text of further arguments, each `", "` then the argument at level `2`. -/
def CExpr.tailText : List CExpr → List Char
  | [] => []
  | b :: r => ',' :: ' ' :: (b.text 2 ++ CExpr.tailText r)
end

/-- An expression as a function-body statement. -/
def eStmt (e : CExpr) : FnBodyRoundTrip.BodyStmt := ⟨e.wax, e.text 1, e.kinds 0, 64 * e.size + 8⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
