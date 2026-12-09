module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.OpaqueExample

/-! # Regression: an explicit post-test request against a buried request

Inputs `a, b`, requests `r lo ≤ r hi : () → ()`.

- `post l` tests `a` and then, in both branches, makes the explicit request
  `let y = r_l(a) in y`; `buried l'` is the test-free leaf
  `let z = a in let y = r_l'(z) in y`, with the request behind a pure alias.
  `post l ⊑ buried l'` exactly when `l ≤ l'` (`buried_iff`): a changed head label
  is rejected. The left request's tag is matched by the buried request; the test
  is inserted into the leaf, and the alias is removed by `let`-beta;
- **a changed operand is rejected**: `post l ⋢ onB l`, where the buried request is
  on `b` (`onB_not`). At the canonical codes the two operands differ.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab

/-- **Explicit post-test request against a buried request**: refinement exactly
when the labels are ordered. -/
theorem buried_iff (l l' : Lv) : Ref ((post l).term true) (buried l') N ↔ l ≤ l' :=
  buried_iff_proof l l'

/-- **A changed operand is rejected.** -/
theorem onB_not (l : Lv) : ¬ Ref ((post l).term true) (onB l) N :=
  onB_proof l

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample
