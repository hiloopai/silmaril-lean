module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # A written CFG whose layout differs from the reified rendering

The signature of `PreTestKTreeReqExample`: a pure generator `g`, the test,
requests `r_l : () → (() × ()) + unit` and `s_m : () → ()`, input `a`.
`codeW l m` is written structured λSSA with **region lets** (not joins) for
`g(a)` and `r_l(a)`, and a **compound returned operand** for the inner test:
  `let z = g(a) in`
  `case test(z) of`
  `  inl _ => let x = r_l(a) in`
  `      case x of`
  `        inl q => let (y, w) = q in`
  `          br (case test(g(y)) of inl _ => (let v = s_m(w) in v) | inr _ => y)`
  `      | inr _ => br a`
  `| inr _ => br a`
It compiles to `PreTestKTreeNormExample.t l m`, but its guarded embedding is
not the guarded reification of that term (which has native joins for each
`let` and a case region for the returned operand). `codeWA l m` tests `g(a)`
instead of `g(y)` (compiles to `tA l m`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (R Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (g r dTest dInner Γ7)

set_option backward.isDefEq.respectTransparency false

/-- The written code, with the key operand `k` of the second test (over
`w, y, q, x, _, z, a`). -/
abbrev codeWK (l m : Lv) {k : LetCase.LocallyNameless.Tm Empty Sig 7}
    (dk : Derivation Sig (.nil : Ctx Empty (Ty Unit)) Γ7 k N) : Code Sig Δa N :=
  .let₁ (A := N) ⟨_, .op (f := g) (.bv (ι := 0))⟩
    (.case (A := .unit) (B := .unit) ⟨_, dTest (.bv (ι := 0))⟩
      (.let₁ (A := R) ⟨_, .op (f := r l) (.bv (ι := 2))⟩
        (.case (A := .product N N) (B := .unit) ⟨_, .bv (ι := 0)⟩
          (.let₂ (A := N) (B := N) ⟨_, .bv (ι := 0)⟩ (.br ⟨_, dInner m dk⟩))
          (.br ⟨_, .bv (ι := 4)⟩)))
      (.br ⟨_, .bv (ι := 2)⟩))

/-- The second test on `g(y)`. -/
abbrev codeW (l m : Lv) : Code Sig Δa N := codeWK l m (.op (f := g) (.bv (ι := 1)))

/-- The second test on `g(a)`. -/
abbrev codeWA (l m : Lv) : Code Sig Δa N := codeWK l m (.op (f := g) (.bv (ι := 6)))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample
