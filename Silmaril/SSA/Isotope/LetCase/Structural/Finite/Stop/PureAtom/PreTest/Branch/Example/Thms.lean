module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BranchExample

/-! # Regression: tests on request replies

The pure test `test : () → unit + unit`, requests `r lo ≤ r hi : () → ()` that
return atoms, and one input atom `a`. The reply `x` of `r(a)` is tested.

- **the repeated test is redundant**, derivably: in `rep l`, `x` is tested
  again after the further request `r(x)`; by branch reconstruction
  (`request_branch_known`) and case and `let` beta, `rep l ≡ once l`. Both
  requests stay, in order (`rep_equiv`);
- **neither request is dropped**: `once l ⋢ dropT l`, the term without the
  second request (`once_not_drop`). When `test(x)` is `inl`, `once l` completes
  `r(a)` and leaves `r(x)` pending, which `dropT l` never does;
- **a test on a genuinely different reply is not resolved**: `diff l` tests the
  new reply `y` of `r(x)` instead of `x`, and `diff l ⋢ once l`
  (`diff_not_once`). The separating test model answers `inl` only at the code
  `input 7`; the run where `r(a)` replies `input 7` and `r(x)` replies
  `input 8` returns `x` in `diff l` and `y` in `once l`. Replies are arbitrary
  codes, so distinct replies are separated by the model, not by an equality
  test in the term language;
- **readback through the request**: `once l ⊑ once l'` exactly when `l ≤ l'`
  (`once_iff`, by `PreTest.prefix_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₁

/-- **The repeated test after a further request is redundant**, derivably,
with both requests kept. -/
theorem rep_equiv (l : Lv) : Equiv TEff.pure Γ₀ Δ₁ (rep l) (once l) N :=
  rep_proof l

/-- **Neither request is dropped.** -/
theorem once_not_drop (l : Lv) : ¬ Ref (once l) (dropT l) N :=
  once_drop_proof l

/-- **A test on a different reply is not resolved by the first test.** -/
theorem diff_not_once (l : Lv) : ¬ Ref (diff l) (once l) N :=
  diff_once_proof l

/-- **Readback through the request**: `once l ⊑ once l'` exactly when `l ≤ l'`
(`PreTest.prefix_iff`, with the body testing the reply). -/
theorem once_iff (l l' : Lv) : Ref (once l) (once l') N ↔ l ≤ l' :=
  once_iff_proof l l'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample
