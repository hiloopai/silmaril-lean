module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Example.Defs

/-! # An explicit post-test request against a buried request

The signature of `PreTestBranchExample` (pure `test : () → unit + unit`, requests
`r lo ≤ r hi : () → ()`), and two input atoms `a, b` (`a` is `bv 1`).

- `post l` is the tree `case test(a) of inl _ => (let y = r_l(a) in y) | inr _ => (let y = r_l(a) in y)`:
  the request is explicit and comes after a test;
- `buried l` is the test-free term `let z = a in let y = r_l(z) in y`: the same
  request, behind a pure alias, inside one opaque leaf;
- `onB l` is `let y = r_l(b) in y`: the operand changed to `b`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (Skel TSig)
open PreGenExample (Lv N)
open PreTestBranchExample (Sig r)
open PreTestSkelExample (SK lf)

/-- `a, b`: `a` is `bv 1`, `b` is `bv 0`. -/
abbrev Δab : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

/-- `let y = r_l(a) in y`, as a tree. -/
def reqA (l : Lv) : SK Δab := .req () l l (.var 1 () rfl) () rfl (lf 0 0 rfl rfl)

/-- The explicit request after a test of `a`. -/
abbrev post (l : Lv) : SK Δab := .test 1 rfl (reqA l) (reqA l)

/-- `let z = a in let y = r_l(z) in y`. -/
abbrev buried (l : Lv) : Tm Empty Sig 2 :=
  .let₁ (.bv 1) (.let₁ (.op (r l) (.bv 0)) (.bv 0))

abbrev dBuried (l : Lv) : Derivation Sig Γ₀ Δab (buried l) N :=
  .let₁ (.bv (ι := 1)) (.let₁ (.op (f := r l) (.bv (ι := 0))) (.bv (ι := 0)))

/-- `let y = r_l(b) in y`. -/
abbrev onB (l : Lv) : Tm Empty Sig 2 := .let₁ (.op (r l) (.bv 0)) (.bv 0)

abbrev dOnB (l : Lv) : Derivation Sig Γ₀ Δab (onB l) N :=
  .let₁ (.op (f := r l) (.bv (ι := 0))) (.bv (ι := 0))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample
