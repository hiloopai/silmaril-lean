module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SymOp.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SymOpExample

/-! # Regression: requests on product operands

Inputs `a, b`, requests `r lo ≤ r hi : () × () → ()` on a **pair** operand.

- **pair aliases are removed derivably**: `let p = (a, b) in let (u, w) = p in
  let y = r_l((u, w)) in y ≡ let y = r_l((a, b)) in y` (`buried_direct`);
- `post l` tests `a` and then makes the explicit request on the symbolic operand
  `(a, b)`; `post l ⊑ buried l'` exactly when `l ≤ l'` (`buried_iff`): a changed
  label is rejected, and the hidden operand is matched by its code;
- **a swapped operand is rejected**: `post l ⋢ swapped l`, where the operand is
  `(b, a)` (`swapped_not`). At the canonical codes the operand codes differ,
  and symbolic operands are determined by their codes.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab

/-- **Pair aliases are removed derivably.** -/
theorem buried_equiv (l : Lv) : Equiv TEff.pure Γ₀ Δab (buried l) (direct l) N :=
  buried_direct l

/-- **An explicit product-operand request against the request behind pair
aliases.** -/
theorem buried_iff (l l' : Lv) : Ref ((post l).term true) (buried l') N ↔ l ≤ l' :=
  buried_iff_proof l l'

/-- **A swapped operand is rejected.** -/
theorem swapped_not (l : Lv) : ¬ Ref ((post l).term true) (swapped l) N :=
  swapped_proof l

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample
