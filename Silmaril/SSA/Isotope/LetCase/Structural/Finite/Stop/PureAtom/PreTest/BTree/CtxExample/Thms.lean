module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.CtxExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtxExample

/-! # Regression: a composite input `x : (() × ()) + unit`

The input context `Γx = a : (), x : (() × ()) + unit` is **not atomic**. The
hand-written term `body m eA` unpacks `x`: in the pair case it **tests the
component** `y`, then requests `s_m(z)` or returns `y`; in the unit case it
returns `a`. The other side `uIn m'` reads `x` through a pure alias `c` and
eliminates it by its shape; its pair tree **re-tests** `y`, with a different
contradictory branch.

Each side has one `BTree` witness per input shape, related to its opening by
derivable equality: `body m eA` is literally a built term (`built_open`), and
the alias is removed under the opening (`open_equiv`). `slot_iff` reduces the
comparison to the witnesses over the flattened atom slots, which `btree_iff`
compares at the canonical codes.

- `body_uIn_iff` / `uIn_body_iff`: refinement in both directions holds exactly
  when the labels are ordered;
- **a changed component is rejected** (`component_not`): `s` requested on `y`
  instead of `z`, in the pair shape;
- **a changed reachable request is rejected** (`request_not`): a request in the
  unit shape.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg body eA)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Γx

/-- **The hand-written term against the aliased built term.** -/
theorem body_uIn_iff (m m' : Lv) : Ref (body m eA) (uIn m') N ↔ m ≤ m' :=
  body_uIn_iff_proof m m'

/-- **The aliased built term against the hand-written term.** -/
theorem uIn_body_iff (m m' : Lv) : Ref (uIn m) (body m' eA) N ↔ m ≤ m' :=
  uIn_body_iff_proof m m'

/-- **A changed component is rejected.** -/
theorem component_not (m m' : Lv) : ¬ Ref (body m eA) (uY m') N :=
  component_not_proof m m'

/-- **A changed reachable request is rejected.** -/
theorem request_not (m m' : Lv) : ¬ Ref (body m eA) (uU m') N :=
  request_not_proof m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample
