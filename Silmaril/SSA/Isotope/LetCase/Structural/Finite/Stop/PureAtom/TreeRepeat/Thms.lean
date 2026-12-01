module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat

/-! # Shared sum trees whose leaves repeat ancestor keys

`tree_repeats_iff` extends `SumTree.tree_iff`: leaf lists may now contain
exact repeats of any ancestor key, weakened to the leaf, at any positions,
mixed with new keys that may use the payloads. Node keys must still differ
from their ancestors' keys (`KeysOK`); leaves only need `LeafOK`.

`tree_normalize` is the native step. Every filled tree is natively equal to
a filled tree of the same shape whose leaf lists avoid the ancestor keys
(`FillOK`). Each leaf repeat is read as the injection of the payload of its
ancestor:
- Each leaf is first put in substitution form (`bind_beta`).
- A typed known-key list maps every weakened ancestor key to its payload
  injection. It is extended at every node and weakened through every branch.
- At a node with key `e`, the whole subtree is the instantiation at `e` of a
  hole form. In that form every repeat of `e`, at every descendant leaf, reads
  a hole slot threaded through the descendant branches. `case_known` (through
  `collapse_hole_left` and `collapse_hole_right`) fills the hole with the
  payload injection. This happens only under the node's own case; no call is
  equated with an injection in an unrelated context.
- Each leaf then drops its known entries (a typed filter/slot substitution)
  and is put back in binding form.

Then `tree_iff` applies to the normalized fills, and validity transfers by
soundness.

Not covered:
- internal nodes whose key exactly repeats an ancestor key. Pruning such a
  node to its known branch needs a typed renaming of the remaining subtree by
  the payload, and is left open;
- trees that differ between the two programs;
- effectful requests inside the tree.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Leaf repeats of ancestor keys normalize away natively. -/
theorem tree_normalize (T : SumTree Φ Δ) {C : Ty α} (F : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.LeafOK pe F) :
    ∃ F' : T.Fill C, Equiv pe Γ₀ Δ (T.term F) (T.term F') C ∧ T.FillOK pe .root F' :=
  TreeRepeatProofs.tree_normalize T F hk hF

/-- Completeness for shared trees whose leaves may repeat ancestor keys. -/
theorem tree_repeats_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : SumTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.LeafOK pe F) (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  TreeRepeatProofs.tree_repeats_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree
