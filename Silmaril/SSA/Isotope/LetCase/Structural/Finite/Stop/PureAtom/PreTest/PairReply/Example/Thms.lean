module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReplyExample

/-! # Regression: requests with a pair reply

One input `a`, requests `r lo ≤ r hi : () → () × ()` whose reply is a pair of
atoms, bound by `let (y, z) = r_l(a) in …` (`Skel.req2`).

- `pick l` tests the first reply component `y` and returns the second one `z`
  (left branch) or `y` itself (right branch); `pick l ⊑ pick l'` exactly when
  `l ≤ l'` (`pick_iff`; the `←` direction goes through `tree_iff_opaque`);
- **a swapped component is rejected**: `pick l ⋢ swapped l'` for all labels, where
  `swapped` returns `y` on the left branch and `z` on the right (`swapped_not`).
  The two components are distinct fresh codes at the canonical reply;
- **an opaque leaf destructuring the reply**: `let (y, z) = r_l(a) in z ⊑
  let p = r_{l'}(a) in let (u, w) = p in w` exactly when `l ≤ l'` (`second_iff`; the
  `←` direction goes through `tree_term_iff`), and the leaf returning `u` instead
  is rejected (`viaPFst_not`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.product N N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **Testing one reply component while returning the other.** -/
theorem pick_iff (l l' : Lv) : Ref ((pick l).term true) ((pick l').term true) N ↔ l ≤ l' :=
  pick_iff_proof l l'

/-- **A swapped reply component is rejected.** -/
theorem swapped_not (l l' : Lv) : ¬ Ref ((pick l).term true) ((swapped l').term true) N :=
  swapped_proof l l'

/-- **A pair reply destructured inside an opaque leaf.** -/
theorem second_iff (l l' : Lv) : Ref ((second l).term true) (viaP l') N ↔ l ≤ l' :=
  second_iff_proof l l'

/-- **The other component behind the alias is rejected.** -/
theorem viaPFst_not (l l' : Lv) : ¬ Ref ((second l).term true) (viaPFst l') N :=
  viaPFst_proof l l'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample
