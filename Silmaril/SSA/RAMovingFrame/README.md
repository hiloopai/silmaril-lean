# Moving frames and loops in Neel Krishnaswami’s *ssa-v2*

This extension of §§9.5–9.6 uses the machine, separation algebra, nominal
outcomes and loops of **Neel Krishnaswami**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and notices](../../../NOTICES/KrishnaswamiSSA).
The refinements, characterizations and counterexamples here are new. The fixed-frame proof adapts
Krishnaswami’s proof of agreement in `Run.IterAgree`. The moving-frame
proofs use his existing `Par.RelNom` and `Par.RelNomIter` rules.

Import `Silmaril.SSA.RAMovingFrame.Thms`. Names below are in
`Silmaril.SSA.RAMovingFrame`. Build with
`lake build --wfail +Silmaril.SSA.RAMovingFrame.Thms`.

## Choosing an observation

| Question in §9.5 | Entry points | What the comparison keeps |
| --- | --- | --- |
| (c), (g) Fixed frames and loops | `refines_dagger`, `refines_total` | Exact nominal outcomes, specification faults at top |
| (d), (g) Changing frames and loops | `nominal_dagger`, `release_separates_orders` | Exact outcomes and three further moving-frame observations |
| (e) Changes to views or histories | `logRefAt_dagger`, `logRefAt_total`, `logRefAt_pool` | Results modulo private names, with related final stores |
| (e) Unused reads and overwritten writes | `eliminate_read_iff`, `eliminate_write_iff` | Criteria for enabled standalone rewrites under the stated support assumptions |
| (d), (e), (g) Combining changes in a moving frame | `named_dagger`, `named_append_rounds`, `named_pool` | Visible history embeddings and matching concrete private names in replay |

These results use Krishnaswami’s `raW` atomic operations on nominal
locations. Reads acquire the selected message view. Writes publish
the issuing view updated at the chosen timestamp. Successful CAS
uses the immediate successor. Fork copies a view and join takes a
pointwise maximum. The machine has no mixed-width byte accesses,
Sail exceptions, non-atomic races, fences or promises. Operational
ports to other machines have their own observation domains.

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

## Repeated elimination across frame changes and loop rounds

`Overwrites` is a coinductive **syntax** condition. Each changed node
writes once in the implementation and twice in the specification, at
one fixed location through one view key. Each specification continuation
has finite support. The condition on the two payloads is checked again
at every node. Rewriting may continue forever or stop at an arbitrary
common subtree. `overwrite_once` and `overwrites_bind` give constructors
for clients. `last_step` keeps the writer current. `expand_related`
composes a new gap with the existing clock instead of overwriting old
messages. `overwrites_replay` proves refinement even for a nonterminating
sequence of eliminations. It can feed both separation rules above.

`overwrites_along` gives `AlongReplay` on the original environment.
This includes all four moving-frame observations, with a visible final
embedding for each exit. It requires safety on the short program’s
part and `SeesOld` at each frame. The frame must leave x to the writer
and all its views at x must refer to messages in the **original** log.
`join_seesOld` discharges this when the frame fits the initial part.
The other frame cells may change and the environment need not be nominal.
The extra write is scheduled before the matching write in the same frame.
Every short step costs one or two real steps. The proof keeps an
intermediate configuration for divergence and replays each marked move.
`along_trans` composes these observations.

`writeRound` and `overwriteRound` are bodies for the existing
`Tree.dagger`. Input-dependent payloads and control select return or
another round. `overwrite_dagger` proves the syntax condition,
`write_loop_safe` discharges safety, and `overwrite_loop_along` combines
the results. `write_loop_diverges` constructs an infinite run when
every round continues. `spin_pair` gives two such actual loops with
constant payloads and the moving-frame comparison. Use `atLast_nonempty`
for initial states. No fairness, finite unrolling bound or termination
assumption is imposed.

These repeated deletions are guarded by concrete writes. Arbitrary
intervening computations between rewritten nodes, updates at noncurrent
locations, and frames that begin to rely on newly issued timestamps
are outside this rule. The general exact loop rules above have different
hypotheses and preserve the full log.

## Fault-top refinement modulo private names (§9.5e.1–3, g)

`Logs false` fixes all timelines and allows forward movement of views
on the implementation side. `Logs true` also allows the embeddings
described above. `LogOrder` compares two original `Nom.Res` outcomes
by finding a common scope and result and related stores. `LogRefAt`
compares trees at the same store, with specification faults at top,
exit inclusion up to `LogOrder`, and preservation of may-divergence.
`refAt_log` embeds the original refinement in either order.
`replay_log` puts the write eliminations above into the second order.

* `tracks_rename` renames keys, views, payloads and the clock
  simultaneously. `logs_smul`, `logOrder_rep` and `logOrder_nu`
  transport the relation through permutations, changes of representative
  and enclosing scopes. The support condition on hidden messages is
  essential to the argument that a representative of the shorter log
  supplies enough names for the longer one.
* `logOrder_refl`, `logOrder_trans`, `logRefAt_refl` and
  `logRefAt_trans` give preorders on outcomes and trees.
  `logRefAt_bind_left` works with the same supported continuation.
  `logRefAt_bind_right` only needs the continuation comparison at
  actual exits. Both require a supported implementation prefix.
* `upLogs` closes a postcondition under the selected order.
  `supports_upLogs` preserves its support, and `logs_sc` preserves the
  thread-indexed current heap. `logRefAt_triple` and `logRefAt_total`
  need the comparison only on the owned parts and a supported
  specification postcondition. They yield the closed postcondition
  with the original frame at all framed exits.
* `logRefAt_dagger` lifts either nominal order to arbitrary loop bodies.
  Both functions and the implementation invariant must have finite
  support. Every concrete implementation back edge must restore the
  invariant. The body comparison holds only at states in that invariant.
  There is no specification triple or global safety hypothesis. The
  proof replays the specification from the related state at each round.
  On an infinite path it permutes the implementation back edge and
  continuation to follow fresh representatives of the specification.
  This theorem compares nominal outcomes at a fixed initial state.
  It imposes no syntactic restriction on the code inside a round.

## Unused reads (§9.5e.4) and allocation

`introduce_read` proves that an unused read before **any** continuation
refines the continuation under `LogRefAt false`. The part must contain
the reader's view and the history. Eliminating the read requires more.
`QuietRead` says that some readable message carries a view already
dominated pointwise by the reader. Choosing it leaves the store
unchanged. `eliminate_read` and `eliminate_read_along` validate elimination
before any finitely supported continuation in the original exact orders,
including all moving frames. `eliminate_read_iff` proves necessity even
in the view-only order for an enabled standalone discarded read.

`Downward` requires every view, including views in messages, to dominate
the message it points to in each present history. `downward_quiet`
uses well-formedness to find that message. `Stamped` requires each
message's view to carry its own timestamp at the publishing location.
`downward_step` preserves both properties on the concrete machine.
The stamp is used for successful CAS. The allocation case requires
`AllocReady`. `downward_reaches` gives preservation throughout any
allocation-free tree, including arbitrary loop iterations.

Freshness alone does **not** preserve the proposed invariant.
`downward_alloc_iff` gives the exact additional condition for fresh
allocation. Every old view must dominate the allocating thread's view,
which is published at timestamp zero of the new history.
`allocation_counterexample` constructs a well-formed, downward,
self-stamped store with a writer at time one and another thread at
time zero. A real allocation by the writer then forces the other
thread's first read of the fresh key to advance its view at the old
key. The invariant and standalone elimination both fail. This
qualifies the outline in §9.5(e) without changing the pinned machine.

## Changing histories inside general moving-frame loops (§9.5d–g)

`FrameReplay` records the four observations of `AlongReplay` at one
starting configuration. `NamedReplay F s` quantifies over environments
whose frames satisfy F, at each fitting initial state. As in
Krishnaswami’s `RefNom`, the environment is named and its initial
state is supported by the bound. The bound contains s and the part’s
support. Here **both sets of private names match exactly** at exits.
The final clock can depend on the run and must be visible in every
state of that environment.

* `frame_tracks` replays a safe tree from a related part.
  `frame_trans` composes the embeddings. `named_refl` and
  `named_trans` give a preorder. `named_of_along`, `named_read`
  and `named_overwrites` supply concrete comparisons.
* `named_bind` sequences two changes. It requires a supported, safe
  implementation prefix and a supported specification continuation.
  The continuation comparison and its specification's safety are
  tested on the ordinary exits of the implementation prefix.
* `named_dagger` allows any supported bodies. Both must be safe
  on each **implementation** invariant state. The implementation
  must restore the invariant on every ordinary back edge.
  After matching a round at the same part, the proof replays its
  specification from the possibly different part reached in the
  preceding round. The name bound grows by the names made by
  either participant. The proof uses Krishnaswami’s `Par.AlongIter`
  decomposition. It includes silent rounds, divergence within a
  round, infinitely many back edges, and infinitely many marked
  environment moves. For the last case an environment flag records
  whether a round contained a marked move.
* `named_overwrite_rounds` replaces the semantic comparison premise
  by equality or the concrete `Overwrites` rule. The location and
  writer can vary across rounds. At each changed round the writer
  is current and all permitted frames satisfy `SeesOld` there.
  Arbitrary common code may follow the changed writes within each
  round. `readback_spin` discharges the safety and invariant obligations
  for loops with a real read after each retained write. Both loops
  have infinite executions. All frames fitting the initial part
  are admitted.

The general rule uses a named environment to decompose a loop into
rounds without capturing a private name. It does not assert loop
monotonicity of unrestricted `RefAlong`. The guarded rule
`overwrite_loop_along` above needs no such assumption.

## From moving frames to triples and two-thread pools

`named_fixed` freezes any permitted frame and yields `LogRefAt true`
on the **joined** store. It requires a safe, finitely supported
implementation. `named_triple` and `named_total` use only the empty
frame, which F must admit. They give triples with postcondition
`upLogs true Q` over all compatible frames.

`logRefAt_inter` and `logRefAt_pool` work in either log order, given
refinement of the first thread on the initial whole store. Both
versions of that thread are safe on one part, and the other thread
is safe on a separate part. The common bound supports the trees
and contains the names of the whole store. The proofs use
Krishnaswami’s `Sched.out_inter_seq_left` and his equivalence between
interleaving trees and two-thread pools. They preserve both return
values in the nominal outcome, compare the final logs and preserve
may-divergence. The pool result has no fault-top alternative.

`named_pool` supplies the initial comparison by freezing the partner’s
part. Only the initial partner must satisfy F. Locality and absence
of blocking allow the optimized thread to run first in the sequential
image. This result does not match the partner’s schedule or permit
both threads to own the same history.

## Counterexample for unrestricted environments (§9.5d, g)

`unrestricted_loop_counterexample` disproves the extension of
one-way loop monotonicity to Krishnaswami’s unrestricted `RefAlong`
with its four observations. Both bodies have a common finite support,
are safe on the initial part, and restore that part at every back edge.
At each input the short body refines the long one in **every**
environment. The loop fails the same comparison.
`release_separates_orders` also proves that these same loops do refine
under `RefNom`. `unrestricted_bind_counterexample` gives the failure
with a single common continuation.

The part initially holds two zero views. In the first round of
`releaseBody`, the longer program forks and immediately joins a fresh
view. The shorter program simply returns the next input. The second
round joins view 1 into view 0. No memory history is involved.

* `temporary_along` proves the first-round comparison for any return
  value. The extra fork and join can wait until after all the moves of
  a finite prefix. They restore the part, and the result and part
  forget the private name. Infinitely many environment moves alone
  require no program steps.
* `enumeration_witness` shows the obstruction after the second round
  is attached. The environment can move only after view 1 has been
  released. It then makes marked moves, requesting each natural-number
  name outside the initial finite bound in turn. The short program
  permits infinitely many such moves. The long program must first
  bind a name outside that bound. The accumulated run bound remembers
  this name even after the join and forbids the move requesting it.
  The initial bound can contain any prescribed finite set.

This obstruction uses the infinite marked-move observation and an
environment inspecting the numerical order of names. It does not
refute fixed-frame loop refinement or the named composition rules.

## Exact criterion for standalone overwrite elimination (§9.5e, §9.6)

`Appends w τ x` says that the writer and history are present and
that **every legal next write lies beyond every existing message**.
A legal time is any vacant slot strictly above the writer’s view.
`AtLast.appends` shows that a current writer suffices. A stale
writer also qualifies if the interval from its view to the last
message has no hole. Vacancies below its view do not matter.

* `eliminate_write_requires_appends` proves necessity under
  `LogRefAt true` for enabled standalone writes, with arbitrary
  payloads. If there is an interior hole, take the first legal
  slot. Any two-write execution ends strictly later. An embedding
  that covers its writer view must stretch the timeline at that
  slot. Strict growth then places the last old message beyond
  every old message and both new writes, which is impossible.
* `eliminate_write_iff` gives both directions when the deleted
  payload’s names are in the retained payload or equal to the
  location. Necessity concerns this log order and the immediate
  return. It is not a characterization for other observations or
  for arbitrary continuations that may erase distinctions.
* `expand_write_appends` and `appends_step` justify the gap and
  show that the writer becomes current. `eliminate_write_appends`,
  `overwrites_replay_appends`, `overwrites_along_appends` and
  `named_append_rounds` replace the earlier current-writer
  assumption with `Appends`. The support, safety and frame
  visibility conditions of those rules are unchanged.
* `stale_overwrite_example` constructs a downward, self-stamped
  store for any positive n. The writer sees zero and the log
  has messages at zero and n. For two identical payloads the
  rewrite holds exactly when n is one.
