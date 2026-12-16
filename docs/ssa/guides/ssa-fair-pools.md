# Fair scheduling for Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** wrote *ssa-v2*, including the scheduler, nominal
pools and the proposal *λ_lab with assertions: fork and join — a plan*,
`notes/lab-assertions-fork.md` §§4, 7 (stage 9), at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[permission and provenance notice](../../NOTICES/KrishnaswamiSSA/README.md).
The definitions, proofs and counterexamples in this extension are new.
The [pinned port](ssa-krishnaswami.md) is unchanged.

Import [`Silmaril.SSA.FairPools.Thms`](../../Silmaril/SSA/FairPools/Thms.lean).
Names below are in `SSA.FairPools`.

## Which infinite schedules count?

A thread is identified by its id. `Weak` gives a turn to any thread
continuously enabled on a suffix. `Strong` gives infinitely many turns to
each thread enabled infinitely often. `Strong.weak` proves the implication.
An unborn thread has no eligibility. If an id is reused, strong fairness
counts its occurrences together.

Section 4.2 draws on Ernst-Rüdiger Olderog and Krzysztof R. Apt,
[*Fairness in Parallel Programs: The Transformational Approach*](compilers/ssa-v2/papers.md).
Two rules must be distinguished.

- `Ageing` formalizes the note’s rule of decrementing only enabled
  competitors. `Ageing.weak` needs only finite populations on individual
  turns. `ageing_starvation` shows why the same proof cannot give strong
  fairness in general. Thread zero is eligible on even turns. All other
  threads stay eligible and one joins per turn. At turn `2k`, one of the
  `k+1` competitors present at turn `k` has escaped the last `k` choices.
  Its priority is at least as good as zero’s, so zero can lose every time.
  This availability trace cannot arise on the original blocking
  scheduler, as the source-specific theorem below shows.
- `Scheduled` uses absolute natural deadlines. Choose an eligible id
  with least deadline and reset it to the next turn number plus an
  arbitrary natural delay. Give new ids such a deadline too. Weak mode
  forgets deadlines across gaps in eligibility. Strong mode retains
  them. Only finitely many ids have appeared at any finite time.
  After time `D`, nobody can enter the finite set with deadline at
  most `D`. Each selection from it removes a member.

`Scheduled.fair` proves soundness for every choice of delays and ties.
`scheduled_iff` proves completeness. The existence proof looks ahead
to the next selection before reset, or bounds the remaining eligible
turns if there is no such selection. Execution of the local rule needs
no lookahead. There is no population bound or probability distribution.

## Finite outcomes and divergence

`runFair` is a relational outcome handler. Its finite and infinite
executions check the local deadline rule. It uses the original
`St.enabled` and `Machine.withSched.Exits (turn …)`, with the source’s
freshness constraints. It does not construct a new effect tree with a
random action.

| Source claim | API | Scope |
| --- | --- | --- |
| §4.1, finite prefixes | `allowed_iff`, `History.allowed`, `History.extend` | Every finite enabled record is realizable. From its endpoint some finite extension can finish, fault, block or reach bottom, or a strongly fair infinite path preserves the recorded choices and endpoint. |
| §4.2, finite observations | `poolStep_iff`, `selects_iff`, `exits_iff`, `faults_iff` | Exact pool exits including bound names and world, and the same reachable faults. |
| §4.2, tree observations | `exitsTo_run_iff`, `faults_run_iff`, `Diverges.run`, `runFair_eq` | For an equivariant machine, only the inner divergence marker may be removed from the source outcome. Fresh results agree modulo nominal binding. Faults mask the result set. |
| §4.2, infinite runs | `diverges_iff`, `diverges_iff_fairPath`, `bottom_no_path` | A reachable bottom thread can diverge inside one turn. Excluding that possibility, divergence is exactly a fair infinite sequence of completed turns. A single bottom thread refutes the unrestricted equivalence. |

The extension theorem allows resampling delays to replay the prefix.
An infinite path witnesses fresh names per round. The theorem records
the enabled sets, choices and endpoint without specifying the earlier
delay values or a globally unique supply of names.

## Enabled-only ageing on the original blocking scheduler

Import [`Silmaril.SSA.FairPools.Ageing.Thms`](../../Silmaril/SSA/FairPools/Ageing/Thms.lean).
**The proposed integer rule realizes exactly strong fairness on
Krishnaswami’s source pools.** It works for all trees and arbitrarily
many fresh forks. The general availability counterexample above
cannot occur on these paths. This result depends on how a thread
can lose eligibility.

1. `Round.disables` keeps the acting id in the source’s classification
   of turns. A live unselected thread keeps its tree. Its join target
   cannot become a waiting target again. Ended children cannot step,
   and a fresh fork cannot reuse a name still in the join node’s support.
   Only a rival taking the same lock can disable the thread.
2. Suppose a recurrently enabled thread is starved. Weak fairness
   forces infinitely many losses of eligibility. The first loss
   identifies a pending acquisition. The waiter’s priority eventually
   becomes negative. All acquirers of that lock age together.
   Among those with priority no greater than the waiter’s, each
   disabling turn removes its winner. This finite set cannot gain
   members through births, resets or arrivals from other actions.
   This proves `Aged.strong`.
3. Conversely, `Strong.ageing` counts the eligible losses before
   the next selection, or all remaining eligible turns if there is no
   such selection. Strong fairness makes this number finite.
   `Path.aged_iff` and `Path.aged_iff_scheduled` identify the exact
   infinite traces.

`History.weigh` replays each finite history with arbitrary nonnegative
terminal priorities, including a tie for a final faulting or divergent
turn. `ageSelects_iff`, `ageExits_iff`, `ageFaults_iff` and
`ageDiverges_iff` characterize the integer handler. `runAged_eq`
equates its outcomes with `runFair .strong`. `runAged_out` compares
them to the original effect tree under machine equivariance. The
same reachable-bottom qualification applies. The turn classification
adapts the reasoning in `lean/SSA/Thread/Pool.lean`. The proof about
competition at a lock and the replay constructions are new.

## Waiting obligations

`Weak.discharge` and `Strong.discharge` use a natural-number rank.
While pending, the rank cannot increase. A transfer of ownership or
a turn of the owner must decrease the rank or discharge the obligation.
The owner must be eligible throughout the wait (weak) or recurrently
if the wait persists (strong). A persistent obligation would stabilize
at a minimum rank with one owner, contradicting fairness. These are
trace lemmas. Program proofs must establish the rank and eligibility
conditions, including transfers at fork. The semantic CSL rules below
work directly with the source resource-annotated steps.

## Obligations in concurrent separation logic

Import [`Silmaril.SSA.FairPools.CSL.Thms`](../../Silmaril/SSA/FairPools/CSL/Thms.lean).
These new rules in `SSA.FairPools.CSL` address the proposed transfer
of obligations at fork (§4.2). They use Krishnaswami’s
`lean/SSA/Thread/PoolParts.lean`, `PoolSafe.lean` and
`PoolClosed.lean`. The originals supply the separation algebra,
resource-annotated thread steps, safety predicate `Machine.SafeD`,
table agreement and preservation of `Pool.Good`.

A `Duty M sem G n t c p` commits thread `t`, at continuation `c`
with part `p`, to making goal `G` true. Check the duty beside **every**
compatible environment in a good pool. A pending duty needs an
eligible owner. An owner step must establish the goal or leave a
smaller duty with a live thread. `Duty.live` excludes bottom, return
and stop. The natural rank bounds owner turns and transfers. It
does not bound time spent waiting for a turn.

| Rule | What it establishes |
| --- | --- |
| `Execution.good` | Goodness is required initially and preserved at every turn, with separately recorded fresh and learnt names. |
| `Owed.step`, `Owed.ready`, `Owed.eventual` | Competitors preserve the owner’s tree and part. A finite execution cannot run out of moves with a pending duty. Weak fairness of legal ghost steps forces eventual discharge. |
| `Duty.base` | A framed machine action must admit a fresh result. Every possible split of the resulting state establishes the goal or leaves a duty in the continuation. |
| `Duty.release` | Safety provides the held share and invariant resource. Agreement with the table makes release possible. Every release publishes the resource. |
| `Duty.fork`, `Execution.fork_release` | Transfer the duty on the precise child part. For an immediate child release, identify both scheduled turns, the fresh id, the split of the parent part and the published resource. |
| `Execution.acquire_strong` | Whenever the waiter still occupies its slot, require publication or a duty to publish. Strong fairness then gives acquisition despite contention. |
| `Execution.acquire_weak` | One initial publication or duty suffices if other turns preserve publication once it occurs while this thread waits. |

`Execution.acquired` records the old share, exact invariant resource,
held share, resulting part and continuation. These are semantic
judgments for closed, resource-annotated executions beside a fixed
frame. Their fairness premise concerns admissible `Pool.Step` turns.
They do not change the syntax of assertions or imply that arbitrary
physical CAS fairness gives fairness of these turns. There is no
completeness claim for unbounded or cyclic dependencies.

## CAS and propagation

Import [`Silmaril.SSA.FairPools.Spin.Thms`](../../Silmaril/SSA/FairPools/Spin/Thms.lean).
The names here are in `SSA.FairPools.Spin`. The underlying lock
implementation is the [Stage 8 RA bridge](ssa-ra-model-bridge.md#memory-resident-spin-locks).
`By` records the id in an original `Turn` constructor. `Miss` records
the held message read by the original CAS, whose scratch view is
discarded. `advance_iff`, `retry_iff` and `step_iff` prove exact erasure
of these labels. `Eligible` counts both advancing turns and failed
probes. A blocked spinner stays eligible.

Section 4.2 credits Ori Lahav, Egor Namakonov, Jonas Oberhauser,
Anton Podkopaev and Viktor Vafeiadis,
[*Making Weak Memory Models Fair*](compilers/ssa-v2/papers.md).
Here `Trace.propagates` is a new condition for the private words
without silent propagation steps. If a word eventually remains at
timestamp at least `b`, each thread eventually stops observing
timestamps below `b` there. A successful CAS already reads the newest
message. `Trace.latest.propagates` proves that always using the newest
message suffices. This condition does not constrain arbitrary RA data
accesses or establish equivalence to a fairness condition on execution
graphs.

**Stage 9 needs a blocking hypothesis.** In `Trace.progress`, weak
thread fairness and propagation imply either recurrent advancing turns
or an eventually constant state with a spinner and no possible
advance. In the latter case any possible advance would have to get
a turn. If that thread misses instead, it is acquiring a persistently
free lock. `Miss.stale` and `Trace.stable_win` rule this out.
`FairDiverges.project` therefore reflects divergence into the abstract
RA lock table when `Unblocked` excludes reachable blocked spins. It
includes a reachable bottom thread. The projected divergence is
existential over unrestricted abstract schedules. For the original
standard heap, `FairDiverges.standard` additionally requires the
bridge's `Certified` premise. A Stage 8 total triple supplies the
blocking hypothesis and excludes divergence by
`unblocked_of_total` and `total_no_fair_divergence`.

| Checked CAS trace | Scheduling | Memory | Why the abstract pool does not diverge |
| --- | --- | --- | --- |
| `stale_polls` (extends Stage 8’s `poll_diverges`) | Strong | The only thread keeps reading an obsolete held message. | A single acquisition finishes. |
| `starved_release` | The holder never runs. | Newest | The child can release and the main thread can acquire. |
| `blocked` | Strong | Newest | A held lock without a releaser blocks the only thread. |

The first two examples prove `Unblocked` at every reachable prefix.
The third refutes unconditional reflection even with both fairness
hypotheses.

## A closed program with starvation

`race` allocates and acquires a lock, then forks a child that tries
to acquire it. The parent releases and retakes it forever by
Krishnaswami's `Tree.dagger`. `fork_starvation` proves both traces
below possible after the **same** three advancing turns of
`startRace`. The root, allocated lock and child are distinct. The
lock word gains two messages per cycle. Both traces satisfy strong
fairness of physical threads and propagation. The child never wins.

| Variant | Four turns, in order | Extra guarantee |
| --- | --- | --- |
| `false` | Child misses twice, parent releases, parent reacquires | Every probe sees the newest message. |
| `true` | Child misses, parent releases, child misses on the previous held message, parent reacquires | The child gets a turn on every free interval. Both misses see timestamp `2k+1` in cycle `k`. |

`Trace.tagged` gives an id two deadlines, one for opportunities
to advance and one for turns on which it can only spin.
`Trace.tagged_fair` proves strong thread fairness.
`Trace.tagged_advances` and `Trace.contended_win` give actual progress
with newest probes. A pending acquisition must persist up to a win
and the lock must keep opening if the wait persists. The second
starvation trace satisfies even `Trace.tagged`, so mere propagation
cannot replace newest probes in this argument. The first trace shows
why newest probes and strong physical thread fairness alone are
insufficient. This is a program in the source tree language with the
Stage 8 CAS interpretation. It is distinct from the unbounded
enabled-only ageing example.

`fork_blocking` runs the **same** source tree with the original
blocking lock table. On a reachable weakly fair suffix the only
thread chosen is the parent, though the child is eligible on every
other turn. Strong fairness forbids this schedule and hence so does
the source integer rule. In contrast, `Trace.ageing` realizes
both strongly fair physical CAS traces by the integer rule, counting
blocked probes as turns. The child gets infinitely many turns there,
yet never acquires the lock.

## Polling a release/acquire flag

Import [`Silmaril.SSA.FairPools.Polling.Thms`](../../Silmaril/SSA/FairPools/Polling/Thms.lean).
This is the ordinary data loop in the scheduling table of
Krishnaswami’s fork plan §4.1. The program, fairness predicate for
data and proofs in `SSA.FairPools.Polling` are new. They use the
[RA bridge](ssa-ra-model-bridge.md) and Krishnaswami’s
`lean/SSA/Model/RAState.lean` histories and views.

`Sample` records the timestamp of a selected read. It checks the
issuing thread’s view, the message, the continuation and the exact
memory after the view update. `read_iff` proves erasure into the
original turn in both directions. `samples_exist` labels all reads
by a given thread at a given address on an infinite trace.
`current` shows that a well-formed memory always offers its newest
message at a live address.

`Propagates` constrains those observations. If an address remains
live with clock at least `b` from some point on, reads below `b`
must eventually cease. `Latest.propagates` gives one sufficient
policy. No turns are required by this predicate. The separate
`Spin.Trace.propagates` concerns failed CAS probes only.

`returns` handles a polling thread anywhere in a growing pool.
Assume initially well-formed memory, weak scheduling fairness,
propagation for the reader and a stable signal. Stability means
that on a suffix the address remains live, its clock is at least
`b`, and **all** messages at or above `b` contain one. Other threads
cannot remove or replace the pending reader. It will read one and
return. A brief pulse or a write that can be overwritten need not
satisfy the stability premise.

### What does the forked program guarantee?

`startFlag` starts with a zero cell. The parent forks and polls until
it sees one. The child writes one and stays active by repeatedly
reading the cell. `flag_publishes` derives the write from weak
scheduling alone. `flag_returns` adds propagation for the parent and
identifies the fresh child, the write turn, its positive timestamp
and a later parent read of **that very timestamp**. It derives
stability and memory validity for every interleaving. This is
liveness of the parent. The child deliberately runs forever.
The program uses the unannotated RA tree semantics and makes no
claim of exclusive CSL ownership of the shared flag.

`fork_write` reaches the same publication at timestamp one in two
turns. `alternatives` identifies the possible next reads. Reading
zero again leaves even the parent’s committed view unchanged.

| Theorem | Execution after that write | Outcome |
| --- | --- | --- |
| `stale_forever` | Alternate both threads. The parent reads zero, the child reads one. | Scheduling is strongly fair. Every labelling of the parent’s reads fails propagation. |
| `starved_reader` | Schedule only the child. Every read sees the newest message. | The parent remains eligible forever without a turn. |
| `arbitrary_delay`, `flag_delay` | Schedule any finite number of stale reads, then a current read. | Strong scheduling fairness and propagation hold. There is no uniform bound on the delay, even measured in parent reads. |

The memory condition is specific to the timestamp model without
silent steps (§4.2). Equivalence with the execution-graph conditions
of [Lahav and coauthors](compilers/ssa-v2/papers.md) remains open.

## Check

```sh
lake build --wfail +Silmaril.SSA.FairPools.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.Thms
lake build --wfail +Silmaril.SSA.FairPools.Ageing.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.Ageing.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.Ageing.Thms
lake build --wfail +Silmaril.SSA.FairPools.Spin.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.Spin.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.Spin.Thms
lake build --wfail +Silmaril.SSA.FairPools.CSL.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.CSL.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.CSL.Thms
lake build --wfail +Silmaril.SSA.FairPools.Polling.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FairPools.Polling.Thms
lake env leanchecker --fresh Silmaril.SSA.FairPools.Polling.Thms
```
