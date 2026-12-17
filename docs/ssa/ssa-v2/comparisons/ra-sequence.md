# Exact RA refinement across alternating reads and writes

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §9.5(a–c,g), leaves open how the
[original refinement order][orders] compares with DKL trace inclusion.
These are **new Silmaril proofs** using **Yotam Dvir, Ohad Kammar and
Ori Lahav**, [*A Denotational Approach to Release/Acquire Concurrency*][full],
ESOP 2024, full version, Fig. 5 and §§6–7. See the
[read comparison][reads] for the edition and modeling conventions.

**For arbitrary finite alternation, the original framed order is
equivalent to inclusion of exact, uninterrupted DKL evaluations.**
Each such implementation evaluation also belongs to the specification's
concrete and abstract denotations. For write-read elimination we prove
inclusion on **all** interrupted traces. The [general interrupted comparison](ra-interference.md) proves
abstract inclusion for arbitrary alternation and refutes concrete inclusion
already at two keys.

## The two sides of the equivalence

Use namespace `SSA.RARelease.Sequence`. [`Prog`][defs] branches on
acquire replies, issues release writes and returns a result. The
footprint is `Fin n`. Payloads have finite type `V`. In the pinned
machine both `V` and the result type have nominal instances. Apply the
statements pointwise to closed instances of code with parameters.

| [`refines_iff`][api] | Quantifiers and observations |
|---|---|
| `(raW ℕ V).Refines p.tree q.tree (RADKL.compatible n V)` | For every represented opening part and **every** frame whose join exists, compare exact nominal outcomes of the implementation `p` with the specification `q`. Keys below `n` own whole histories. Key `n` holds the reader. `safe` and `exits_unbound` discharge faults, divergence and private names. Other cells stay fixed. |
| `Matches p q` | For **every** valid finite rational memory and every downward starting view, each `Run` of `p` has a run of `q` with the **same complete final memory, view and value**. No interference or spontaneous view forwarding. `publishes_iff` checks the store condition against Fig. 5, including separation of the whole interval. |

[Compatible histories][packing] have disjoint rational intervals,
downward message views and minimal messages on cycles. Numeric clocks
preserve and reflect order on occupied endpoints at each key. The
pinned machine itself demands less well-formedness. This theorem uses
the stated precondition throughout.

## Proof and clients

- [`run_iff_exit`][api] fixes a clock ordered on the **target** memory
  before running either program. Every release persists. When decoding
  a matching exit, the target supplies the start of each new segment.
  In reverse, the [unit-interval construction][grid] reinterprets the
  numeric store in another valid rational memory. A slot `t` occupies
  `(t − 1, t]`. The universal memory quantifier permits this change.
- [`padded_iff`][padded] needs just **one** store per opening memory and
  view. Give endpoint rank `r` the number `(b + 1) * r + b`, with
  `b ≥ p.budget`, the largest number of writes on any branch. A clock
  on the target can assign the new endpoints to vacant slots while
  keeping every occupied opening slot fixed. No bound on `q` is needed.
- [`Run.sound`, `refines_trace`][api] use Mumble to put a complete
  evaluation in a single DKL transition. The abstract denotation uses
  the retroactive presentation of Lemma 7.4. Its equivalence to
  compositional abstract closure is DKL's result. This argument does
  not recover an evaluation from an arbitrary closed trace.
- `ofProgram_tree` identifies the prior compiler exactly.
  [`Examples.prefix_abstract`, `Examples.send_exact`][client] use both
  comparisons and forward a stored value into another publication.

## Write, then read the same location

The optimized program `forward i v` writes `v` and returns `v`.
The original `readback i v` writes `v` and returns the subsequent read.

| [Checked claim][law] | Evidence |
|---|---|
| §9.5(a), write-read elimination | `eliminate` is exact even with an arbitrary sequential continuation. `write_read` and `write_read_abstract` prove the source law with all interruptions. The written message itself can be read without changing the view. |
| Introducing the read | `reverse_iff` holds exactly when [`Appends`][app] holds. Every vacancy above the writer must lie after the last message. Equal payloads do not hide a change in the reader's view. |
| All snapshots, compact clocks | `compact` passes the reverse test for every snapshot, downward view and frame. `Boundary.one_packing_fails` and `negative` refute the global pinned and both closed inclusions. Choosing an arbitrary packing per state, sufficient in the read-prefix theorem, ceases to suffice here. |
| Unobservable interval starts | `Boundary.gap_run` inserts false at time 1 and reads true at 2. `no_gap` excludes true if the segment at 2 starts at 0 instead of 1. `same_packing` shows that **every** packing of the first opening also represents the second. |
| A single opening, every clock | `Boundary.initial_exact` passes the reverse test for the sole false message at 0 under every packing and frame. `interruption` adds true at 2 between the write and the read. Even abstract closure cannot make `forward` return true. |

These failures concern weakened tests and the reverse optimization.
The [two-key separation](ra-interference.md) passes the full all-histories test.
The [earlier history separation][prefix] refutes the converse comparison
even if the observer ignores the final reader. CAS, allocation, parallel
composition, infinite runs and full abstraction are outside this fragment.

## Public import

Run `lake build --wfail +Silmaril.SSA.RARelease.Sequence.Examples`, then
`lake env lean -DwarningAsError=true Client.lean` on the following.

```lean
import Silmaril.SSA.RARelease.Sequence.Examples
open SSA SSA.RARelease.Sequence
#print axioms refines_iff
#print axioms padded_iff
#check Boundary.one_packing_fails

example (i : Fin 2) (v : Bool) :
    RARelease.Traces.Incl (forward i v).abstractDen (readback i v).abstractDen :=
  write_read_abstract i v

example (v : Bool) :
    Matches (.put 0 v (Examples.send v)) (.put 0 v (.get 0 Examples.send)) :=
  Examples.send_exact v
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ra.md#what-the-orders-compare
[full]: https://www.cs.tau.ac.il/~orilahav/papers/esop24full.pdf
[reads]: ra-dkl.md
[prefix]: ra-release.md
[defs]: ../../../../Silmaril/SSA/RARelease/Sequence/Defs.lean
[api]: ../../../../Silmaril/SSA/RARelease/Sequence/Thms.lean
[packing]: ../../../../Silmaril/SSA/RADKL/Bridge/Defs.lean
[grid]: ../../../../Silmaril/Proofs/SSA/RARelease/Sequence/Grid.lean
[padded]: ../../../../Silmaril/SSA/RARelease/Sequence/Packing/Thms.lean
[client]: ../../../../Silmaril/SSA/RARelease/Sequence/Examples.lean
[law]: ../../../../Silmaril/SSA/RARelease/Sequence/Readback/Thms.lean
[app]: ../../../../Silmaril/SSA/RAMovingFrame/Defs.lean
