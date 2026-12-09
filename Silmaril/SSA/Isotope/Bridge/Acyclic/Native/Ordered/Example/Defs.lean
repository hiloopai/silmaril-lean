module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # A written acyclic λSSA endpoint with a nested reply and generator tests

The signature of `PreTestKTreeReqExample`: a pure generator `g : () → ()`,
requests `r_l : () → (() × ()) + unit` and `s_m : () → ()`, input `a`.

`codeT l m` is structured acyclic λSSA (`Code`, joins and cases):

  `join z = g(a) in`
  `case test(z) of`
  `  inl _ => join x = r_l(a) in`
  `      case x of`
  `        inl q => let (y, w) = q in`
  `          case test(g(y)) of inl _ => (join v = s_m(w) in br v) | inr _ => br y`
  `      | inr _ => br a`
  `| inr _ => br a`

`codeTA l m` tests `g(a)` instead of `g(y)` after the reply. Each join
compiles to one LetCase `let`; the compiled terms are `PreTestKTreeNormExample.t`
and `tA`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample

open LetCase.LocallyNameless (Derivation Tm)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (R Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (g r s dTest Γ7)

set_option backward.isDefEq.respectTransparency false

/-- The written code, with the key operand `k` of the second test (over
`w, y, q, x, _, z, a`). -/
abbrev codeK (l m : Lv) {k : LetCase.LocallyNameless.Tm Empty Sig 7}
    (dk : Derivation Sig (.nil : Ctx Empty (Ty Unit)) Γ7 k N) : Code Sig Δa N :=
  .join (.br ⟨_, .op (f := g) (.bv (ι := 0))⟩)
    (.case ⟨_, dTest (.bv (ι := 0))⟩
      (.join (.br ⟨_, .op (f := r l) (.bv (ι := 2))⟩)
        (.case ⟨_, .bv (ι := 0)⟩
          (.let₂ ⟨_, .bv (ι := 0)⟩
            (.case ⟨_, dTest dk⟩
              (.join (.br ⟨_, .op (f := s m) (.bv (ι := 1))⟩) (.br ⟨_, .bv (ι := 0)⟩))
              (.br ⟨_, .bv (ι := 2)⟩)))
          (.br ⟨_, .bv (ι := 4)⟩)))
      (.br ⟨_, .bv (ι := 2)⟩))

/-- The second test on `g(y)`, the reply's first component. -/
abbrev codeT (l m : Lv) : Code Sig Δa N := codeK l m (.op (f := g) (.bv (ι := 1)))

/-- The second test on `g(a)`. -/
abbrev codeTA (l m : Lv) : Code Sig Δa N := codeK l m (.op (f := g) (.bv (ι := 6)))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample
