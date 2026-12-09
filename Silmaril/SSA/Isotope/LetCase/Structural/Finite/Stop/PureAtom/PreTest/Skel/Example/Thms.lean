module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SkelExample

/-! # Regression: a skeleton with a test on a later reply

```
let x = r(a) in case test(x) of
  inl _ => let y = r(x) in
           case test(y) of
             inl _ => case test(x) of inl _ => leaf₁ | inr _ => leaf₂
           | inr _ => x
| inr _ => x
```
- **the first test decides whether the second request runs, and both labels are
  read back**: for `good`, refinement holds exactly when `l₁ ≤ l₁'` and
  `l₂ ≤ l₂'` (`good_iff`). The second label is read in the models answering
  `inl` at the first reply, where the second request runs;
- **the inconsistent repeated branch is unreachable**: in `good` the leaves of
  the repeated test's `inr` branch are `x` on the left and `y` on the right,
  which are unrelated, and refinement still holds. Pruning the repeated test
  removes them (`skel_pruned`);
- **a test of the second reply is meaningful**: in `bad`, on the reachable path
  the left term returns `y` and the right term `x`, and refinement fails
  (`bad_not`). The separating run replies `input 7` to the first request and
  `input 8` to the second.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestBranchExample (Δ₁)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₁

/-- **Both labels are read back; the unreachable branch is not compared.** -/
theorem good_iff (l₁ l₁' l₂ l₂' : Lv) :
    Ref (skel l₁ l₁' l₂ l₂' good).left (skel l₁ l₁' l₂ l₂' good).right N ↔
      l₁ ≤ l₁' ∧ l₂ ≤ l₂' :=
  ⟨good_le, fun h => good_ref h.1 h.2⟩

/-- **A test of the second reply is meaningful.** -/
theorem bad_not_ref (l : Lv) : ¬ Ref (skel l l l l bad).left (skel l l l l bad).right N :=
  bad_not l

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample
