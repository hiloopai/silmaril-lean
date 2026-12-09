module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TreesExample

/-! # Regression: independent request/test trees

- **test-order permutation**: `xa l` tests the reply `x` and then the input `a`;
  `ax l'` tests `a` and then `x`. `xa l ⊑ ax l'` exactly when `l ≤ l'`
  (`perm_iff`). Splitting `ax` on `x` and pruning gives `xa` (`body_perm`);
- **one-sided redundant test**: `red l` tests `x` twice before the reachable
  request `r(x)`; it is derivably equal to `plain l`, which tests it once
  (`red_equiv`);
- **the reachable request still prevents a wrong refinement**: dropping the
  second request, `red l ⋢ drop l` (`red_not_drop`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestBranchExample (Δ₁)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₁

/-- **Test-order permutation.** -/
theorem perm_iff (l l' : Lv) : Ref ((xa l).term true) ((ax l').term true) N ↔ l ≤ l' :=
  perm_iff_proof l l'

/-- **A one-sided redundant test is removed**, derivably. -/
theorem red_equiv (l : Lv) : Equiv TEff.pure Γ₀ Δ₁ ((red l).term true) ((plain l).term true) N :=
  red_proof l

/-- **The reachable request still prevents a wrong refinement.** -/
theorem red_not_drop (l : Lv) : ¬ Ref ((red l).term true) ((drop l).term true) N :=
  red_drop_proof l

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample
