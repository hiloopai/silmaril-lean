# Moving frames and loops in Neel Krishnaswami’s *ssa-v2*

This extension of §§9.5–9.6 uses the machine, separation algebra, nominal
outcomes and loops of **Neel Krishnaswami**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and notices](../../../NOTICES/KrishnaswamiSSA).
The theorems here are new one-way results. The fixed-frame proof adapts
Krishnaswami’s proof of agreement in `Run.IterAgree`. The moving-frame
proofs use his existing `Par.RelNom` and `Par.RelNomIter` rules.

Import `Silmaril.SSA.RAMovingFrame.Thms`. Names below are in
`Silmaril.SSA.RAMovingFrame`. Build with
`lake build --wfail +Silmaril.SSA.RAMovingFrame.Thms`.

## Exact observations (§9.5c, d, g)

The left tree implements the right. An exit observes the returned value
**and the entire store**, modulo private names. Refinement also preserves
may-divergence. A fault of the specification is top in the fixed-frame order.
The moving orders also compare frame states reached, divergence at a
particular frame state and runs with infinitely many marked environment moves.

* `along_nominal` restricts `RefAlong` to named environments. For supported
  trees with an implementation that cannot fault on its own part,
  `nominal_refines` and `along_refines` give `Refines` in **every**
  compatible fixed frame. A frozen environment carries that frame. The
  proof chooses private names away from its support and restores the frame
  before comparing nominal outcomes. The specification need not be safe.
* `project_exit` erases moves from a nonfaulting RA thread’s run and keeps
  its exact exit representative. This uses locality of the ordinary machine.
* `nominal_bind` and `nominal_dagger` preserve `RefNom`. Continuations
  need only refine at unframed exits. The loop invariant is an arbitrary
  predicate on the loop input and the owned store. Each implementation
  round must be safe and restore the invariant on **every representative**
  of each unframed back edge. The name bound grows with the input, part
  and fresh names. These rules include infinite and silent rounds.
* `refines_dagger` proves fixed-frame monotonicity from a specification
  body triple and one-way body refinement under the invariant. It works
  for any equivariant machine satisfying `NoInvent`, in particular
  `raW` by `raW_equivariant` and `raW_noInvent`. It uses finite supports
  of the bodies and postconditions. The specification triple excludes the
  fault-top case and supplies the back-edge invariant.
* `Machine.Refines.triple` already transports partial triples.
  `refines_total` transports total triples for `raW`, where no action blocks.

The nominal composition rules quantify over equivariant, name-bounded
environments. They do not prove composition for arbitrary `RefAlong`
environments. The frame may change between steps. It must still join with
the owned part in the well-formed separation algebra. These rules do not
license writes to shared histories, transfer through a lock, or changes to
the exact observed message log.

## Changing views and deleting messages (§9.5e and §9.6)

`Tracks C w u` relates the implementation store `w` to the specification
store `u`. The data and actions are exactly those of `Model.RAMachine`
and the invariant submachine `raW`. A `Clock` embeds each location’s
natural-number timestamps strictly increasingly and fixes zero. At keys
marked `loose`, specification views may lag behind the embedded time.
Elsewhere they agree. With `unshifted (fun _ => True)`, timestamps and
values agree and the relation is Krishnaswami’s forward-view order on
both thread and message views. The cover condition is then automatic
from the hit and vacancy conditions. `tracks_refl` and `tracks_trans`
give identity and composition, including for stretched timelines.

At a history, `History.hit` and `vacant` give identical presence and
payload at embedded times. Only skipped slots can contain extra messages.
A free successor must map to the immediate successor. A CAS that succeeds
at time t must be able to write at t + 1. Strict monotonicity alone
cannot guarantee this. `History.cover` witnesses every specification
message by an implementation message whose embedded view dominates it
and whose payload support, together with the location, covers its names.
This is a sufficient condition for replaying allocations with identical
private names. The relation also accounts for names in views.

* `tracks_enabled` compares fault conditions of individual actions on
  well-formed stores. `tracks_step` simulates **every** legal step, with
  the same bound names and residual tree. This includes allocation, fork,
  join, scheduler choice and both branches of CAS. `tracks_reaches`,
  `tracks_exits`, `tracks_faults` and `tracks_diverges` lift it to any
  tree, including a loop. Reachable faults only transfer left to right.
* `tracks_join` checks cross-part well-formedness. For `Visible C g`,
  every timestamp in a view of the frame, including a message view, must
  be fixed by the clock. The frame must own no history at a loose key.
  `tracks_runs`, `tracks_along_exit`, `tracks_covers`, `tracks_divAt`
  and `tracks_infs` replay the same tree and environment from related
  parts, with the same environment states and private names on both
  sides. They require safety on the implementation part and visibility
  at every environment state. They impose no nominality on the environment.
* `tracks_sc` pulls back the actual thread-indexed assertion `RA.SC`
  with the same observed heap. Well-formedness puts the implementation
  view at a message. Since the specification view is last, the embedded
  time of this message can be neither earlier nor later.
* `expand_write` constructs two legal writes for each legal single write
  at a location where the writer has seen the last message. For a single
  write at n + 1, the long log writes the discarded value at n + 1 and
  the retained value at n + 2. The clock `gap x n` shifts every time
  above n at x. The short log already occupies n + 1, so no successful
  CAS can cross the stretch. All preexisting views are below the cut by
  well-formedness. The discarded payload may mention only x or names
  of the retained payload. This includes all nameless data.

These are one-way observations. A specification reader may see a discarded
message. An environment that refers to a shifted timestamp can distinguish
the stores. Equality of raw logs and arbitrary postconditions are stronger
than this comparison. The numerical machine has no Dvir–Kammar–Lahav
segment structure. Their *A Denotational Approach to Release/Acquire
Concurrency* (ESOP 2024) motivates the question in §9.5. These proofs
do not identify the two semantics or establish their Absorb rule.

## Program refinement and separation triples

`Replay c h d k` requires reachable faults and may-divergence to transfer
and each exit to have a matching run with identical result and private
names. The embedding of the final implementation log into the specification
log may depend on the run. This comparison is stronger about private
names and faulting specifications than a fault-top order on nominal
outcomes. `tracks_replay` applies to any common continuation and
`replay_trans` composes the witnesses.

`expand_step` and `eliminate_write` validate replacing two consecutive
writes by the second, before any finitely supported continuation. Their
premises are `AtLast` at the written key and the payload support condition
above. `atLast_nonempty` constructs a well-formed example for any two
different keys. `eliminate_not_exact` proves that with the same current
location, even with no continuation and even with equal payloads,
the shorter program **never** refines the longer one under `RefAt`.
The writer can advance by one in the former, whereas it always advances
by at least two in the latter.

`replay_triple` and `replay_total` turn replay on each owned part
into partial or total triples over **all** compatible frames. Both
postconditions must have finite support. The implementation postcondition
must include all stores tracking a specification post-state with the same
result. Use `tracks_sc` for a current-heap postcondition. No visibility
condition is needed on those fixed frames because the proof projects a
safe implementation run to the owned part, applies the specification
triple in the empty frame and keeps the original implementation frame.
There is no inference that arbitrary cuts fit every new frame.
