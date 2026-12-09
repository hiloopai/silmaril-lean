module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Example.Defs

/-! # A skeleton with a test on a later reply

The signature of `PreTestBranchExample`: the pure test `test : () → unit + unit`
and requests `r lo ≤ r hi : () → ()` returning atoms, with one input atom `a`.

`skel l₁ l₁' l₂ l₂' inner` is the common skeleton
```
let x = r(a) in                               -- labels l₁ (left), l₁' (right)
case test(x) of
  inl _ => let y = r(x) in inner              -- labels l₂, l₂'
| inr _ => x
```
so the first test decides whether the second request runs. `inner` tests the
second reply `y` and then `x` again:
```
case test(y) of
  inl _ => case test(x) of inl _ => leaf₁ | inr _ => leaf₂
| inr _ => x
```
Below `case test(x) of inl _ => …`, the repeated test of `x` can only take its
left branch: `leaf₂` is unreachable.
- `good`: `leaf₁` is `y` on both sides, and the unreachable `leaf₂` is `x` on the
  left and `y` on the right, which are unrelated;
- `bad`: `leaf₁` is `y` on the left and `x` on the right.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample

open LocallyNameless (Derivation Tm)
open PreTest (Skel)
open PreGenExample (Lv N)
open PreTestBranchExample (Sig Δ₁)

/-- Skeletons over the example signature, with an atom result. -/
abbrev SK {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  Skel Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N) (fun _ => N) () Γ N

/-- `x, a`. -/
abbrev Γ₁ : BoundCtx (Ty Unit) 2 := Δ₁.snoc N

/-- `y, x, a`. -/
abbrev Γ₂ : BoundCtx (Ty Unit) 3 := Γ₁.snoc N

/-- The leaf returning slot `i` on the left and slot `j` on the right. -/
def lf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i j : Fin n) (hi : Γ.get i = N) (hj : Γ.get j = N) :
    SK Γ :=
  .leaf (varDerivation i hi) (varDerivation j hj) trivial trivial

/-- `case test(y) of inl _ => (case test(x) of inl _ => y | inr _ => x/y) | inr _ => x`. -/
def good : SK Γ₂ :=
  .test 0 rfl (.test 1 rfl (lf 0 0 rfl rfl) (lf 1 0 rfl rfl)) (lf 1 1 rfl rfl)

/-- The same with `y` on the left and `x` on the right on the reachable path. -/
def bad : SK Γ₂ :=
  .test 0 rfl (.test 1 rfl (lf 0 1 rfl rfl) (lf 1 0 rfl rfl)) (lf 1 1 rfl rfl)

/-- The body after the first request. -/
abbrev body (l₂ l₂' : Lv) (inner : SK Γ₂) : SK Γ₁ :=
  .test 0 rfl (.req () l₂ l₂' (.var 0 () rfl) () rfl inner) (lf 0 0 rfl rfl)

/-- The common skeleton. -/
abbrev skel (l₁ l₁' l₂ l₂' : Lv) (inner : SK Γ₂) : SK Δ₁ :=
  .req () l₁ l₁' (.var 0 () rfl) () rfl (body l₂ l₂' inner)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample
