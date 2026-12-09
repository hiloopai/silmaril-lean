module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeReqExample

/-! # Regression: generator keys before and after a generic request

One pure generator `g`, a request `r` with nested reply `(() × ()) + unit`, a
request `s`, input `a`.

- `ga_weaken`: the key `g(a)` renamed along the pair reply's weakening is `g(a)`
  over the reply's slots `y, z, a`;
- **`dup_equiv`**: a repeated test of `g(a)` **after the nested reply**, below
  the test of `g(a)` before the request, resolves to the outer branch,
  derivably (pruning through the request's built body); the test of the
  **distinct** key `g(y)` on a reply atom stays;
- **`one_swap_not`**: **a changed reachable branch is rejected**: after the
  reply, a test of `g(y)` is not a test of `g(a)`. At the canonical fresh reply
  the reply atom `y` gets a fresh input code, so `g(y)`'s code differs from
  `g(a)`'s, and a test model answering them differently separates the runs;
- **`one_iff`**: with `g(a)` tested before the request and `g(y)` on the reply's
  component after it, refinement holds exactly when the labels are ordered,
  by `ktree_iff`;
- **`top_opaque_iff`**: a test of `g(a)` before the request against the
  **opaque** leaf making the same request behind a pure alias, by `ktree_iff`
  (its readback splits on `g(a)` and exposes the opaque leaf's request head).
- `exitT_label_not` / `exitT_exitS_not`: packed two-exit encodings (both exits
  of type `()`): the reverse of a strict label in the live exit, and a swap of
  the two exits, are not refinements (test-model runs).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa shp)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem ga_weaken : ga.rename (shp.weaken Δa) = ga' := ga_weaken_proof

theorem dup_equiv (l m : Lv) : Equiv TEff.pure Γ₀ Δa (tDup l m).term (tOne l m).term N :=
  dup_equiv_proof l m

theorem one_swap_not (l l' m m' : Lv) : ¬ Ref (tOne l m).term (tSwap l' m').term N :=
  one_swap_not_proof l l' m m'

theorem one_iff (l l' m m' : Lv) : Ref (tOne l m).term (tOne l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  one_iff_proof l l' m m'

theorem top_opaque_iff (l l' m m' : Lv) :
    Ref (tTop l m).term (leafQ l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  top_opaque_iff_proof l l' m m'

/-! ## Two exits of the same payload type, packed -/

/-- **A strict request label in a live exit** is rejected in the reverse
direction. -/
theorem exitT_label_not : ¬ Ref (exitT .hi) (exitT .lo) exitTy := exitT_label_not_proof

/-- **Swapping two exits of the same payload type is rejected**, for any labels. -/
theorem exitT_exitS_not (l l' : Lv) : ¬ Ref (exitT l) (exitS l') exitTy := exitT_exitS_not_proof l l'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample
