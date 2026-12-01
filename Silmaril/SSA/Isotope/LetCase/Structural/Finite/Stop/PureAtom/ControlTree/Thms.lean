module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

/-! # Shared control trees of pure cases and requests

`ControlTree.tree_iff` joins the two fragments: shared trees of pure sum
cases (`SumTree.tree_iff`) and shared effectful request heads
(`request_lists_iff`). A shared finite control tree may interleave, in any
order:
- cases on fixed declared-pure sum queries;
- effectful requests whose replies are bound for the rest of the tree.

Request arguments may use earlier case payloads and earlier replies. Later
case keys and leaf queries may use replies too. Each program fills the
leaves with its own lists of fixed pure non-product queries and
product-calling bodies. Valid equality then equals native equality,
provided:
- every case key differs from its ancestors' case keys, weakened to the
  node, and every request node is effectful (`KeysOK`);
- every leaf query differs from the ancestors' case keys, weakened to the
  leaf (`FillOK`).

The proof extends the tree induction of `SumTree`. Its premise is equal
runs in every admissible choice model compatible with the path, at every
separated environment.
- **Case node.** A compatible model answers the key with the child payload,
  so the premise descends, as before.
- **Request node.** The path takes a `req` step, which installs no pin and
  only weakens the keys above it. The child compatibility is the parent's at
  the restricted environment, in the same model. Both runs send the same
  pending request, which `pending_cancel` removes at the child's own reply
  slot. No reply type needs to be inhabited. Native request congruence
  rebuilds the node.
- **Leaf.** The path pins are folded into any admissible model, and leaf
  agreement uses the separated-key analysis, unchanged.

Not covered:
- two different control trees in the two programs;
- exact repeats of ancestor case keys. These are normalized by
  `ControlTree.tree_repeats_iff` and `ControlTree.tree_prune_iff`
  (`ControlNormal`);
- non-sum pure scrutinees and requests inside leaf query lists.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Completeness for shared control trees of pure cases and requests. -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.FillOK pe .root F)
    (hF' : T.FillOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ControlTreeProofs.ctl_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
