module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs

/-! # Expressions composing operators and calls

`CExpr` is the generated expression family in which operators and calls compose in both
directions, nested arbitrarily:
* a name `x_k` (`var k`);
* a function name `f_j` (`fn j`);
* any integer binary operator, rotations included, printed as the method `a.rotl(b)` (`bin`);
* a call `f_j(a₁, …, aₖ)` with at least one argument, each argument any `CExpr` (`call j a as`);
* an empty call `f_j()` (`nil j`);
* an integer literal of every `i32`/`i64` bit pattern (`lit t b`), printed as `LexInt.leafKinds`.
  As the receiver of a rotation it is printed as `LexInt.recvKinds` (`(5).rotl(x)`), which
  `kinds` encodes as the receiver level `rlvl = 14`.

`kinds p e` is its token kinds printed at precedence level `p`, parenthesized as production
`Render` prints it. A call is postfix and never needs parentheses; its arguments are printed at
level `2` (`pAssign`). `wax e` is the decompiler's instruction. `size` counts the nodes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Generated expressions composing operators and calls. -/
inductive CExpr where
  | var (k : Nat)
  | fn (j : Nat)
  | bin (o : IntBinOp) (a b : CExpr)
  | call (j : Nat) (a : CExpr) (as : List CExpr)
  | nil (j : Nat)
  | lit (t : IntType) (b : BitVec t.width)

/-- The level a rotation prints its receiver at: `14` for a literal (`recvKinds`), else `13`. -/
def CExpr.rlvl : CExpr → Nat
  | .lit _ _ => 14
  | _ => 13

mutual
/-- The number of nodes. -/
def CExpr.size : CExpr → Nat
  | .var _ => 1
  | .fn _ => 1
  | .bin _ a b => a.size + b.size + 1
  | .call _ a as => a.size + CExpr.listSize as + 2
  | .nil _ => 1
  | .lit _ _ => 1

/-- The number of nodes of a list of expressions. -/
def CExpr.listSize : List CExpr → Nat
  | [] => 0
  | a :: as => a.size + CExpr.listSize as
end

mutual
/-- Token kinds at precedence level `p`. -/
def CExpr.kinds : Nat → CExpr → List Token
  | _, .var k => [.ident (Convert.localName k)]
  | _, .fn j => [.ident (Convert.funcName j)]
  | p, .bin o a b =>
    let body := if isRot o then
        a.kinds a.rlvl ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
      else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body
  | _, .call j a as =>
    .ident (Convert.funcName j) :: .lparen :: (a.kinds 2 ++ CExpr.tailKinds as ++ [.rparen])
  | _, .nil j => [.ident (Convert.funcName j), .lparen, .rparen]
  | p, .lit t b => if 13 < p then LexInt.recvKinds t b else LexInt.leafKinds t p b

/-- The kinds of further arguments, each `,` then the argument at level `2`. -/
def CExpr.tailKinds : List CExpr → List Token
  | [] => []
  | b :: r => .comma :: (b.kinds 2 ++ CExpr.tailKinds r)
end

mutual
/-- The decompiler's instruction. -/
def CExpr.wax : CExpr → Instr Loc
  | .var k => Convert.mk (.get (Convert.ident (Convert.localName k)))
  | .fn j => Convert.mk (.get (Convert.ident (Convert.funcName j)))
  | .bin o a b => binBody o a.wax b.wax
  | .call j a as => Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j))))
      (a.wax :: CExpr.waxs as))
  | .nil j => Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) [])
  | .lit t b => litWax t b

/-- The arguments' instructions. -/
def CExpr.waxs : List CExpr → List (Instr Loc)
  | [] => []
  | a :: r => a.wax :: CExpr.waxs r
end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
