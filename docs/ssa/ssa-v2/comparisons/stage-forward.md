# From an original marked loop to a public stage

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) develops
the loop comparison in *ssa-v2*, `notes/concurrent/refinement.md` §4.15
at `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`. His proofs of
[F0](../krishnaswami-unif-left.md), the comparisons of finite rounds,
the pool simulations and the [split run theorem](../krishnaswami-split-transitions.md)
are essential here. The forward-stage proofs and heap clients in this
topic are independent Silmaril additions. They extend the separate
[reader](stage-reader.md) and use its construction of the next boundary.

For the later S4 theorem see [Krishnaswami's released correction](../krishnaswami-7f394f5c.md).
A [one-lock counterexample](stage-self-lock.md) explains why the historical
invariant could fail even though the historical run simulation holds.

## Two ways to continue

Start an original singleton loop at reservation `D` with a supported
invariant input, a fitting heap and infinitely many marked moves.
The external environment is named at `D`. The public body has a
confined lazy start. Both bodies have the run validity and support
laws of `UnifHypR`, and the mapped original body refines the public
body on its supported invariant inputs. The permanent names include
the support bound for the two bodies and the map.

[`alternative`](../../../../Silmaril/SSA/StageForward/Batch/Thms.lean)
distinguishes two cases at that same reservation, table, principal,
part, token and liberal state.

1. At some reachable original state the principal is absent from the
   active pool and a marked infinite suffix is possible. A pending
   result already counts as absence. Krishnaswami's
   `LeRet.unif_infs_of_left` gives infinitely many marks for the
   **public loop** beside the liberal observer.
2. At every reachable state admitting that suffix the principal
   is active. For every sufficiently large width with a guarded
   simulation, `active_batches` gives **public batch validity** at
   the ungated lazy observer and infinitely many marks at its
   initially shut gate. To obtain one positive batch it suffices to
   have simulations at arbitrarily large widths in this case only.

The first case gives no gated batch through this argument. The outcomes
need not be exclusive. In particular there is no deduction of the
reader's universal `BatchProgress` premise.

## Why the move guards hold

The [rest lemmas](../../../../Silmaril/SSA/StageForward/Rest/Thms.lean)
use a valid round, a reserved principal and an initially empty rest
pool. Only the principal can leave a result. Until collection, the
rest has no thread to schedule. Once the rest is occupied, the
principal is permanently absent from both the round pool and its
outbox. The resumed run merges into the original loop by
Krishnaswami's `resume_merge`. On a marked infinite suffix, activity
of the merged principal rules out results in the rest outbox. After
collection it also rules out an empty rest pool. These arguments
derive the three outbox and occupancy guards of the split move clause
on exactly the suffixes needed by the coinduction.

[`Responses` and `Launch`](../../../../Silmaril/SSA/StageForward/Defs.lean)
ask for related singleton starts, weak split endpoints and guarded
responses to individual steps and moves. They contain no transfer
assumption about infinite runs. In
[`gated_inf`](../../../../Silmaril/SSA/StageForward/Transfer/Thms.lean)
validity supplies the result predicate and soundness supplies safe
actions. A move is matched with the same Boolean mark, followed by
finitely many unmarked moves. The [prefix theorem](stage-prefix.md)
uses name agreement at the endpoints to carry the gate through this
whole response. Feedback collection requires a strictly earlier
marked move. Exit collection can precede the first mark. A marked
quiet move from the initial observer can open the gate immediately.
An initial state alone supplies no move.

[Batching](stage-batch.md) gives a positive threshold on the original
side. At a positive width the continuation is still `Tree.go c`.
[Entry validity](stage-valid.md) applies to both batched bodies.
Krishnaswami's `LeRet.rounds_unif_runs` transfers the mapped batch
to the public batch beside the actual named, gated lazy observer.
Width zero need not preserve the continuation.

## Reader and split obligations

The [reader wrapper](../../../../Silmaril/SSA/StageForward/Reader/Thms.lean)
uses the external join directly on the F0 branch. Otherwise
`StageReader.stage_rounds` finishes externally or produces a marked
external move followed by re-entry. The coinduction adapts
`StageReader.Next.external` and allows a finite tail after the mark.
It only requests launches at active boundaries reachable from the
initial external state, with the same principal and equal or larger
reservations. It never identifies the lazy observer with the actual
external pool.

[`launch_of_run` and `loop_inf_of_split`](../../../../Silmaril/SSA/StageForward/Split/Thms.lean)
specialize the split relation at `f590ad4c`. The adapter recovers the
real initial pair from [StageLink](stage-link.md) and the initialization
clause of `FwdRunOk`. Krishnaswami supplies `fwdStepOk` and
`givenChainOk`. The backward hypothesis plus disjoint ownership
for joins supplies `PEHyp`.

In addition to the supported invariant, body comparison, uniformity
laws and fitting singleton start, the last theorem requires the
backward hypothesis with an equivariant result map to the exit type,
tightness of the environment, disjoint ownership and two open premises.

- [`Moves`](../../../../Silmaril/SSA/StageForward/Split/Defs.lean) quantifies
  `FwdMoveOk` over all observers, their permutation actions, reservations,
  continuation relations, markings and result predicates at the fixed
  result map and original continuation.
- `S4KeepOk` must hold on arbitrarily large positive batches of the two
  bodies, at the given observer, stage relation and invariant. Via
  `fwdRunOk_of` it supplies the split run obligation at that width.

The conclusion is the forward infinite-mark implication for the
singleton. This pilot leaves general S3 moves, S4 preservation and
full uniformity open.

[Singleton entry](stage-entry.md) proves the guarded move case for an
empty rest and initializes S4 at every positive batch width.

## Clients

The [active model](../../../../tests/ssa/stage-forward/Active.lean)
has a silently diverging principal. The marked quiet observer gives
a genuine move response at every positive width, and the model
instantiates the positive batch result. In the
[exiting model](../../../../tests/ssa/stage-forward/Left.lean), a single
return leaves a pending exit and the observer can still mark forever.
The external coinduction applies because every such boundary has a
departure witness. [Controls](../../../../tests/ssa/stage-forward/Controls.lean)
exercise re-entry or external progress at an active boundary, distinguish
the active and exiting cases and reject two mistyped applications.
The clients use identical bodies and the identity reading. They
do not establish the universal split hypotheses.

## A delayed first mark

For a sharper distinction between the two premises, use the
[observer waiting for a result](../../../../tests/ssa/stage-batch/Delayed.lean).
Take both bodies to return `.inl (.num 0)`, let the map be the identity,
and keep `D = G = {0}`, `sd = ∅` and both invariants
`Machine.namesPost Set.univ`. The
[boundary client](../../../../tests/ssa/stage-forward/Demand/Boundary.lean)
checks `EquivRet` at every reservation, input and part, `KeepsNames`,
the forward observer laws, disjoint ownership, external marks and
the initial `StageReader.Next`. The pending exit already witnesses
departure, so `advance` applies with no need to supply a launch.

In fact, the [launch client](../../../../tests/ssa/stage-forward/Demand/Launch.lean)
proves `Launch` at **every** positive width here. It uses Krishnaswami's
`fwdStepOk` and `fwdMoveContOk` and classifies all guarded transitions
from the related real states. The strict gate permits the two sides to
reach a strongly related pair with the gate still closed.

| Transition in the [real trace](../../../../tests/ssa/stage-forward/Demand/Trace.lean) | Mark | State of the principal afterward |
| --- | --- | --- |
| Round returns | Pool step | Pending in the round |
| Exit is collected | No | Active in the rest |
| Rest thread returns | No | Pending in the rest |
| Observer takes the exit | Yes | Absent |
| Observer repeats its quiet move | Yes | Absent |

`originalBatches` checks this marked behavior at every positive
original width. At the third row, `failedGuards` proves that the
rest outbox becomes nonempty and the last active rest thread leaves.
The simulation requires the rest outbox to be empty afterward and
the rest pool to stay occupied. Both conditions fail. [The remaining guard checks](../../../../tests/ssa/stage-forward/Demand/Transitions.lean)
show that the round outbox stays empty and that the implications
for an environment move, a label taking something out or a stop have
false antecedents. The real state at that row admits **no weak split
endpoint at all**, since `FwdAtW.restOut` requires an empty rest outbox.

This isolates the exact break in an attempt to simulate the full
real trace. It is outside the guarded move obligations. It says
nothing by itself about other lazy traces. In particular, proving
that no lazy width marks would require ruling out those traces as
well. That separate negative result is outside this topic.
