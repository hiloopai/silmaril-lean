module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest

/-! # Different test trees as terminal segments of a shared control tree

`ControlTree.test_iff` places the different-order test trees of
`TestTree.tests_iff` below an arbitrary shared, path-distinct control tree
of pure cases and requests.

**What each program supplies.** At each leaf, each program has its own test
tree over the leaf's entry context, with its own bodies.
- Its keys may use earlier case payloads and request replies.
- Tests may be reordered or omitted, and the trees may stop at different
  points.
- Bodies are product-calling and may make requests.

**Condition.** Every tested key must avoid the path's case keys, weakened
to the leaf.

**Proof.** This is not `tests_iff` applied under a compatible-choice
premise. At each leaf:
- **Replay.** Both test trees are replayed natively into one basis made of
  the union of their keys (`TestTree.shared_basis`). The replay happens at
  the leaf's own entry context, so it is segment-local: prefix requests are
  never moved, and no request whose position depends on a pure case is
  replayed to the front.
- **Premise.** The path-compatible premise of the control-tree induction
  moves to the replayed programs.
- **Pin agreement.** For each admissible model at a separated environment,
  the path pins are folded into a compatible model. The basis keys avoid
  the pins, and product-calling bodies, including their effects, do not
  consult the choice. So leaf agreement transfers the runs back.
- **Reflection.** `lists_reflect_runs` reflects the two replayed programs.

**Not covered.**
- Tests straddling different or branch-dependent requests. Each test tree is
  a terminal pure segment; requests appear only in the shared prefix or
  inside bodies.
- Exact repeats of prefix case keys among the tested keys.
- Different prefix trees.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Completeness for a shared control tree ending in each program's own test
trees. -/
theorem test_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.TestFill C) (hk : T.KeysOK pe .root) (hF : T.TestOK pe .root F)
    (hF' : T.TestOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.testTerm F) (T.testTerm F') C ↔
      ValidAt pe (T.testDerivation F) (T.testDerivation F') :=
  ControlTestProofs.test_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
