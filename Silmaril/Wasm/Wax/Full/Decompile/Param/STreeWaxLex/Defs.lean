module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- Match the parentheses emitted by `stParen`. -/
def stParenKinds (needed : Bool) (ks : List Token) : List Token :=
  if needed then .lparen :: (ks ++ [.rparen]) else ks

/-- The token kinds of `stBraced`, around the inner statement's kinds. -/
def stBracedKinds (ks : List Token) : List Token :=
  .lbrace :: (ks ++ [.semi, .rbrace])

/-- The kinds of `STree.text` at precedence `p`. Indentation and line breaks are trivia. -/
def STree.kinds (p : Nat) : STree → List Token
  | .local k => [.ident (Convert.localName k.val)]
  | .bin o a b => stParenKinds (binLvl o < p) <|
      if isRot o then
        a.kinds 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
      else
        a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)
  | .blk e => [.do_, .ident "i32"] ++ stBracedKinds (stParenKinds e.startsWithBlock (e.kinds 1))
  | .ite c a b =>
      .if_ :: (c.kinds 2 ++ [.fatarrow, .ident "i32"] ++
        stBracedKinds (stParenKinds a.startsWithBlock (a.kinds 1)) ++ [.else_] ++
        stBracedKinds (stParenKinds b.startsWithBlock (b.kinds 1)))

/-- The kinds of `STree.stmtText`, including its statement parentheses, before `;`. -/
def STree.stmtKinds (e : STree) : List Token :=
  stParenKinds e.startsWithBlock (e.kinds 1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
