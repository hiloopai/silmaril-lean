module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched

/-! # Different scheduled terminal spines below a shared control tree

`ControlTree.sched_iff` extends `ControlTree.spine_iff` by blocks of pure
queries.

**Setting.** The two programs share a path-distinct control tree of pure
sum cases and requests. At each leaf, each program supplies its own
terminal spine of requests, scheduled with its own blocks of fixed pure
non-product queries, and a pure product-calling body.
- Block keys may use matched case payloads and replies already available,
  never earlier block answers.
- Spines, schedules and lists may all differ between the programs.

**Condition.** The block queries, weakened to the end of the spine, must
avoid the weakened path keys (`SchedLeaf.Avoids`). This is how the same
admissible choice model serves both the prefix cases and the terminal
queries.

**Proof.**
- **Replay.** Each schedule is replayed natively to request-first form: its
  spine, then one list of its queries, then the body
  (`SpineProofs.spine_normal`). The path premise moves to the replayed
  derivations.
- **Alignment.** Fold the path pins into a model at a separated
  environment. There, the replayed spines agree up to their end or a shared
  request with an empty reply.
- **Reflection.**
  - Shared requests are cancelled under unpinned path steps.
  - An empty reply collapses the two suffixes natively, with no condition
    on the unreachable spines or schedules.
  - At the common live end, the pin fold and leaf agreement away from the
    pins give equal runs in every admissible model, and
    `lists_reflect_runs` reflects the two lists.

**Not covered.**
- Block queries that exactly repeat a prefix case key. This is the
  documented avoidance condition. Normalizing such repeats would need the
  whole-control-tree normalization (`ControlTree.tree_prune`) extended to
  scheduled leaves.
- Bodies that make requests.
- Different prefix trees.

**Next route: different pure-test orders inside effectful segments.** At
the root this is solved by hoisting every test into one let-bound basis
(`TestTree.shared_basis`). Inside a segment, the same hoisting applies
between two requests, keyed over the replies available there.
1. Introduce a request-segmented test tree: test trees between consecutive
   requests, each over the segment's input and replies.
2. Hoist each segment's tests into a basis placed right after the
   segment's request, as a `Sched` block over the available replies. This
   is native by the same exact-replay argument (`termB_bsubst` and
   `bind_beta`).
3. This yields a schedule whose body is a case tree on answer variables
   between requests. Generalize `Sched` bodies to such interleaved case
   trees, or prove that the case-on-variables bodies commute past requests,
   which they do since they are pure.
4. Then `sched_iff` (or `spines_iff_dead` at the root) compares the
   replayed programs, with the existing alignment handling different
   request spines.

The remaining technical step is a typed `Sched` replay whose body is
segmented by requests. That is a native replay theorem, not a new
reflection argument.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Completeness for a shared control tree with each program's own scheduled
terminal spines. -/
theorem sched_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.SchedFill C) (hk : T.KeysOK pe .root) (hF : T.SchedOK pe .root F)
    (hF' : T.SchedOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.schedTerm F) (T.schedTerm F') C ↔
      ValidAt pe (T.schedDerivation F) (T.schedDerivation F') :=
  ControlSchedProofs.sched_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
