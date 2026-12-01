module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal

/-! # Exact repeats in shared control trees

These theorems port the pure-tree normalizations (`SumTree.tree_repeats_iff`,
`SumTree.tree_prune_iff`) to control trees with effectful request nodes.
Case keys and leaf queries may exactly repeat ancestor case keys, across any
number of requests. It is enough that case operators are declared pure and
request operators are effectful (`OpsOK`), and that leaves satisfy `LeafOK`.

- `tree_normalize`: with case keys still path-distinct, every fill is
  natively a fill of the same tree whose leaf lists avoid the ancestor keys.
- `tree_prune`: one pruned tree, chosen before any fill, has path-distinct
  case keys, and every fill is natively a fill of it.

Requests are never pinned, erased, commuted or duplicated.
- Known keys are weakened across each reply binder.
- Each case-hole form threads its slot through the requests below it.
- Replacing a call by an injection happens only under the ancestor's own
  case (`case_known`).
- When a repeated case is contracted, every request below it reads its
  argument through the same typed contraction.

Then `ControlTree.tree_iff` applies, and validity transfers by soundness.

The pure-tree theorems are kept as they are; they are the request-free
instances, but are not yet derived from these.

Not covered: two different control trees, and requests inside leaf query
lists.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Leaf repeats across requests normalize away natively. -/
theorem tree_normalize (T : ControlTree Φ Δ) {C : Ty α} (F : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.LeafOK pe F) :
    ∃ F' : T.Fill C, Equiv pe Γ₀ Δ (T.term F) (T.term F') C ∧ T.FillOK pe .root F' :=
  ControlLeavesProofs.tree_normalize T F hk hF

/-- Completeness with leaf repeats across requests. -/
theorem tree_repeats_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.LeafOK pe F) (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ControlLeavesProofs.tree_repeats_iff hps T F F' hk hF hF'

/-- Pruning across requests: one tree, independent of the fills. -/
theorem tree_prune (T : ControlTree Φ Δ) (hP : T.OpsOK pe) :
    ∃ T' : ControlTree Φ Δ, T'.KeysOK pe .root ∧ ∀ {C : Ty α} (F : T.Fill C), T.LeafOK pe F →
      ∃ G : T'.Fill C, Equiv pe Γ₀ Δ (T.term F) (T'.term G) C ∧ T'.LeafOK pe G :=
  ControlNormalProofs.prune_exists T hP

/-- Completeness for shared control trees with exact repeats anywhere. -/
theorem tree_prune_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hP : T.OpsOK pe) (hF : T.LeafOK pe F) (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ControlNormalProofs.tree_prune_iff hps T F F' hP hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
