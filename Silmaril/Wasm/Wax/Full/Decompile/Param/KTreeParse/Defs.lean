module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs

@[expose] public section

/-! # Token kinds of a rendered constant tree with direct calls

This is the proof-free token model for `KTree` (#8720): the operands of `KTree.wax` as production
`Render.expr` prints them and production `lex` reads them. It has the same shape as the
constant-tree model `LexInt.ctreeKinds`, plus one node:
* a parameter is `.ident x_k`;
* a constant leaf is `LexInt.leafKinds t p b`;
* a binary operator, a rotation, and a constant rotation receiver (`recvKinds`) are exactly as in
  `ctreeKinds`;
* a direct call `call j a b` (`f_j(a, b)` in `KTree.wax`) is the callee `.ident f_j`, then `(`,
  `a` and `b` each at `Render.pAssign` (the level `Render.exprs` prints arguments at) separated
  by `,`, then `)`. A call is a postfix expression, so it is parenthesized only above
  `Render.pPostfix`.

This is a model only. `KTreeParse.Tests` checks it against production render and `lex` on
samples. That is executable evidence, not a render or lexer theorem.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The number of leaves and nodes of a tree. -/
def KTree.ksize {t : Silmaril.Wasm.IntType} : KTree t → Nat
  | .param _ => 1
  | .lit _ => 1
  | .bin _ a b => a.ksize + b.ksize + 1
  | .call _ a b => a.ksize + b.ksize + 1

/-- The constant of a constant leaf, if the tree is one. -/
def KTree.lit? {t : Silmaril.Wasm.IntType} : KTree t → Option (BitVec t.width)
  | .lit b => some b
  | _ => none

/-- The token kinds of a constant tree with direct calls, printed at precedence `p`. -/
def ktreeKinds {t : Silmaril.Wasm.IntType} : Nat → KTree t → List Token
  | _, .param k => [.ident (Convert.localName k.val)]
  | p, .lit b => leafKinds t p b
  | p, .bin o a b =>
    let recv := match a.lit? with
      | some c => recvKinds t c
      | none => ktreeKinds Render.pPostfix a
    let body := if isRot o then
        recv ++ [.dot, .ident (rotName o), .lparen] ++ ktreeKinds Render.pAssign b ++ [.rparen]
      else ktreeKinds (binLvl o) a ++ binTok o :: ktreeKinds (binLvl o + 1) b
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body
  | p, .call j a b =>
    let body := .ident (Convert.funcName j) :: .lparen ::
      (ktreeKinds Render.pAssign a ++ .comma :: ktreeKinds Render.pAssign b ++ [.rparen])
    if Render.pPostfix < p then .lparen :: (body ++ [.rparen]) else body

end Silmaril.Wasm.Wax.Full.Decompile.Param
