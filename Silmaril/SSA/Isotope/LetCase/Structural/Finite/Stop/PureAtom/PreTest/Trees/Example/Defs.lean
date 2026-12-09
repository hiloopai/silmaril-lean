module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Example.Defs

/-! # Independent request/test trees

The signature of `PreTestBranchExample` (pure `test : () → unit + unit`,
requests `r lo ≤ r hi : () → ()`), one input atom `a`. Each term is its own
one-sided tree, read on its left side.

- **Test-order permutation**: after `let x = r(a)`, `xa` tests `x` then `a`, and
  `ax` tests `a` then `x`, with the same leaf for each pair of answers:
  `(inl, inl) ↦ x`, `(inl, inr) ↦ a`, `(inr, inl) ↦ a`, `(inr, inr) ↦ x`
  (answers for `x`, then `a`).
- **One-sided redundant test**: `red` tests `x` twice before the reachable request
  `let y = r(x) in y`; `plain` tests it once; `drop` tests it but makes no
  second request.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample

open PreTest (Skel)
open PreGenExample (Lv N)
open PreTestBranchExample (Δ₁)
open PreTestSkelExample (SK Γ₁ lf)

/-- Over `x, a`: test `x`, then `a`. -/
def bodyXA : SK Γ₁ :=
  .test 0 rfl (.test 1 rfl (lf 0 0 rfl rfl) (lf 1 1 rfl rfl))
    (.test 1 rfl (lf 1 1 rfl rfl) (lf 0 0 rfl rfl))

/-- Over `x, a`: test `a`, then `x`. -/
def bodyAX : SK Γ₁ :=
  .test 1 rfl (.test 0 rfl (lf 0 0 rfl rfl) (lf 1 1 rfl rfl))
    (.test 0 rfl (lf 1 1 rfl rfl) (lf 0 0 rfl rfl))

abbrev xa (l : Lv) : SK Δ₁ := .req () l l (.var 0 () rfl) () rfl bodyXA

abbrev ax (l : Lv) : SK Δ₁ := .req () l l (.var 0 () rfl) () rfl bodyAX

/-- `let y = r(x) in y`. -/
def second (l : Lv) : SK Γ₁ := .req () l l (.var 0 () rfl) () rfl (lf 0 0 rfl rfl)

/-- `case test(x) of inl _ => (case test(x) of inl _ => second | inr _ => a) | inr _ => x`. -/
def redBody (l : Lv) : SK Γ₁ :=
  .test 0 rfl (.test 0 rfl (second l) (lf 1 1 rfl rfl)) (lf 0 0 rfl rfl)

/-- `case test(x) of inl _ => second | inr _ => x`. -/
def plainBody (l : Lv) : SK Γ₁ := .test 0 rfl (second l) (lf 0 0 rfl rfl)

/-- `case test(x) of inl _ => x | inr _ => x`: the second request is dropped. -/
def dropBody : SK Γ₁ := .test 0 rfl (lf 0 0 rfl rfl) (lf 0 0 rfl rfl)

abbrev red (l : Lv) : SK Δ₁ := .req () l l (.var 0 () rfl) () rfl (redBody l)

abbrev plain (l : Lv) : SK Δ₁ := .req () l l (.var 0 () rfl) () rfl (plainBody l)

abbrev drop (l : Lv) : SK Δ₁ := .req () l l (.var 0 () rfl) () rfl dropBody

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample
