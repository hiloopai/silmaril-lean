module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReplyExample

/-! # Regression: a nested reply `(atom × atom) + unit`

One input `a`; requests `r : () → (() × ()) + unit` and `s : () → ()`. The generic
request `top l m` (a `GTree.req`) runs `r_l(a)` **once** and continues per reply
shape:
- `inl (y, z)` adds two fresh atom slots and continues with the request/test
  tree `case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y` — a test of a
  reply atom, then a further request on the other reply atom;
- `inr ()` adds **no** atom slot and returns `a` without any further request.

Results:
- `top_coherent`: each shape's opening of the body is, derivably, its
  continuation tree (case, pair and let beta);
- `top_iff`: `top l m ⊑ top l' m'` exactly when `l ≤ l'` and `m ≤ m'`; the `←`
  direction goes through `gtree_iff`, the `→` direction through
  `request_cancel_reply` at the pair reply `inl (5, 6)`;
- **a changed reachable branch is rejected** (`topU_not`): the tree whose unit
  branch requests `s_m(a)` before returning. Exchange cancellation at the unit
  reply `inr ()` compares the two unit branches, and only one of them returns
  without a further exchange.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **Per-shape coherence of the generic request.** -/
theorem coherent (l m : Lv) : (top l m).Coherent := top_coherent l m

/-- **The nested reply `(atom × atom) + unit`, read back through its shapes.** -/
theorem top_iff (l l' m m' : Lv) :
    Ref (top l m).term (top l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  top_iff_proof l l' m m'

/-- **A changed reachable branch is rejected.** -/
theorem topU_not (l l' m m' : Lv) : ¬ Ref (top l m).term (topU l' m').term N :=
  topU_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample
