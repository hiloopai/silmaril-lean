module

public import Silmaril.Logic.Isabelle.HOL.Quotation.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Thms

/-! # HOLCF notation for the optional Isabelle quotation grammar -/

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open scoped Isabelle.HOL.Quotation

/-- HOLCF abbreviations expand inside the shared Isabelle quotation grammar. -/
scoped macro:max "⊥" : isaExpr => `(isaExpr| ‹Syntax.bottom›)

scoped macro:50 x:isaExpr:51 " ⊑ " y:isaExpr:51 : isaExpr =>
  `(isaExpr| ‹Syntax.below› $x $y)

scoped macro:90 f:isaExpr:90 " · " x:isaExpr:91 : isaExpr =>
  `(isaExpr| ‹Syntax.rep› $f $x)

scoped macro:3 "Λ " x:ident ". " t:isaExpr:3 : isaExpr =>
  `(isaExpr| ‹Syntax.abs› (λ$x :: ‹Syntax.D, Syntax.wfD›. $t))

scoped macro:3 &"μ" x:ident ". " t:isaExpr:3 : isaExpr =>
  `(isaExpr| ‹Syntax.fix› (Λ $x. $t))

scoped macro "chainᵢ" "(" Y:isaExpr ")" : isaExpr =>
  `(isaExpr| ⋀i :: ind. $Y i ⊑ $Y (‹Syntax.suc› i))

scoped macro "cfunChainᵢ" "(" F:isaExpr ")" : isaExpr =>
  `(isaExpr| ⋀i :: ind x :: ‹Syntax.D, Syntax.wfD›.
    $F i · x ⊑ $F (‹Syntax.suc› i) · x)

scoped macro "cfunLubᵢ" "(" F:isaExpr ")" : isaExpr =>
  `(isaExpr| Λ x. ‹Syntax.lub› (λi :: ind. $F i · x))

end Silmaril.Logic.Isabelle.Logics.HOLCF
