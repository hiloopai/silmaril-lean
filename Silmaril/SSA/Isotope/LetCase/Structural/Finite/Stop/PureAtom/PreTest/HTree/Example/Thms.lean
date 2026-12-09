module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTreeExample

/-! # Regression: an asymmetric nested-reply comparison without alignment

Requests `r : () → (() × ()) + unit` and `s : () → ()`, one input `a`;
`top l m = let x = r_l(a) in case x of inl p => (let (y, z) = p in M) | inr _ => a`
with `M = case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`, as an
`HTree` (pair shape: two fresh atom slots, a test of the reply atom `y`, then a
generic request `s`; unit shape: no slot, no request).

- `testTop_iff`: a **redundant** test of `a` before the request, on the left
  only: `case test(a) of inl _ => top l m | inr _ => top l m ⊑ top l' m'` exactly
  when `l ≤ l'` and `m ≤ m'`; the `←` direction goes through `htree_iff`, which
  compares the left test against the right generic request without any shared
  shape;
- `top_testTop_iff`: the same with the redundant test on the right only;
- **a changed reachable branch is rejected** (`testTop_U_not`): behind the
  redundant test, against the tree whose unit branch requests `s_m(a)`;
- **a test selecting a changed branch is rejected** (`top_testTopU_not`):
  `top l m ⋢ case test(a) of inl _ => top l' m' | inr _ => topU l' m'`; in the
  test models answering `inr`, the changed unit branch is reachable.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (Δa rtrg)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **A redundant slot test before the nested-reply request, on the left only.** -/
theorem testTop_iff (l l' m m' : Lv) :
    Ref (testTop l m).term (topH l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  testTop_iff_proof l l' m m'

/-- **A redundant slot test before the nested-reply request, on the right only.** -/
theorem top_testTop_iff (l l' m m' : Lv) :
    Ref (topH l m).term (testTop l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  top_testTop_proof l l' m m'

/-- **A changed reachable branch is rejected.** -/
theorem testTop_U_not (l l' m m' : Lv) : ¬ Ref (testTop l m).term (topUH l' m').term N :=
  testTop_U_proof l l' m m'

/-- **A test selecting a changed branch is rejected.** -/
theorem top_testTopU_not (l l' m m' : Lv) : ¬ Ref (topH l m).term (testTopU l' m').term N :=
  top_testTopU_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample
