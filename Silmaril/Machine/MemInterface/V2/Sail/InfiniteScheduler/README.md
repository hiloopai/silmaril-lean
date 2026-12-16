# Infinite Sail runs at Neel Krishnaswami’s SSA scheduler

**Neel Krishnaswami** wrote *ssa-v2*, the scheduler, the concurrent λ_lab
calculus, `Std.prog2` and its CSL proofs. This topic targets
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md).
The stream interpretation, guard removal, loop example and proofs are new
Silmaril work. The pinned port is unchanged.

Import [Thms](Thms.lean). The following client uses the **same two workers**
for program-wide race freedom and an actual divergent execution.

```lean
import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open InfiniteScheduler

example (p : RaceUB.Policy) :
    ¬ RaceUB.Fault (RaceUB.Protocol.schedule (raw 0)) id p RaceUB.Protocol.step
      start (SchedulerRA.single 1 1) ∧
    (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run workers.pool) workers.mem.heap := by
  obtain ⟨q, c, names, init, source, runs, checked, links, ra, pinned⟩ := workers_run
  exact ⟨program_drf workers_protected _ p _, pinned⟩
```

## Two programs

- **Krishnaswami’s lock program.** [`prog2_body`](Programs.lean) and
  [`prog2_erased`](Fork.lean) identify the actual allocation, creation and
  fork continuations in `lean/SSA/Std/ExampleLock.lean`. [`allocation`](Entry.lean)
  realizes any non-root address from the empty heap. The first raw tick selects
  a fresh mutex. The syntax proof checks both fork branches at that name.
  `prog2_drf` excludes races across **all** raw offers after allocation.
  [`prog2_no_infinite`](RawRuns.lean) uses source totality to exclude any
  infinite execution of that graph on any base. The
  [finite example](../MixedScheduler/Locking.lean) separately exhibits both
  return values, including the final source free.
- **Two recursive writers.** [`worker`](Programs.lean) is a new sorted
  region based on `Std.child2`. Its recursive label repeats acquire, write 1,
  release. [`loop_unfold`](Loop.lean) derives the tree equation from
  `CTm.den` and `Tree.dagger_fix`. Two existing threads start with that
  code, an installed mutex and one mapped byte. [`workers_run`](Alternating.lean)
  constructs an alternating execution on all three bases and both source
  machines. [`workers_stamps`](History.lean) proves that even identical
  stores have distinct persistent timestamps in every such Sail RA stream.
  The race proof covers all schedules. Divergence is exhibited on one schedule.
  No CSL derivation or freedom from every source fault is claimed for this loop.

## Proof index

| Question | Results and hypotheses |
| --- | --- |
| What is infinite? | [`Runs`, `MemoryPath`](Defs.lean) fix one control state, tick and byte heap at each index. RA and TSO quantify over a **single stream of full machine states** with adjacent steps. [`Feasible`, `RawRuns`](Streams.lean) take just the initial byte heap. |
| When do finite cuts suffice? | [`cuts_iff`, `checked_iff`](Memories.lean) require a common control stream and specified byte observations. [`sc_of_cuts`](Prefixes.lean) cancels a common prefix using determinism for fixed replies. [`Protocol.extendible`](../RaceUB/RA/Thms.lean) and `chain` choose successors from the preceding state. Unrelated executions of unbounded length supply no such control stream. |
| Which weak observations survive? | [`MixedScheduler.tso_prefix`](../MixedScheduler/Buffer.lean) includes pending stores of each byte’s unique owner. [`drained_cut`](History.lean) recovers global memory at drained cuts. `to_tso` gives one immediately propagating witness. `history_persists` and `store_stamps` preserve messages within a Sail RA run. |
| What makes this a source execution? | [`replay`, `source_prefix`](Replay.lean) require exact initial byte agreement, a well-formed source memory, reserved heap support and mapped accesses or source fault freedom. [`Linked`](Trace.lean) fixes one source configuration per cut and a finite name binder per tick. [`compress`, `diverges`](Divergence.lean) remove finish acknowledgements using a decreasing count of active pool IDs. The increasing subsequence takes real `PoolStep` and `RAModelBridge.Step` turns forever. |
| Where does program-wide safety come from? | [`raw`, `Protected`, `Invariant`](Syntax.lean) remove the permission test and inspect the actual erased trees at every depth and reply. The root is reserved and distinct from all children. The only way to establish the held flag is to acquire the designated mutex. [`program_drf`, `annotate_path`, `annotate_prefix`](RawGraph.lean) derive every permission, even at a tentative offer. [`raw_iff`](RawRuns.lean) then compares actual raw streams with annotated SC. |
| Can the source block, fault or return? | [`enabled_at`, `stuck_at`, `fault_at`](Outcomes.lean) exclude a returned pool or a cut with no enabled thread. An empty base action can still witness blocking alongside another moving thread. A reachable source fault overrides outcomes. [`correct_diverges`, `total_excludes`](Contracts.lean) apply direct and institutional CSL certificates. [`bottom_obstruction`](Bottom.lean) refutes the converse from source divergence to an infinite target run. |

The scheduler correspondence uses `notes/concurrent/model.md` §5.5,
`notes/concurrent/proofs-safety.md` K2, and
`lean/SSA/Thread/{State,Run,Pool}.lean`. The
[public clients](../../../../../../tests/ssa/sail-infinite-scheduler/Client.lean)
combine `raw_iff` with direct `RAModelBridge.typed_correct` under
`CRule.NoEqEffect` and institutional `ReleaseAcquire.closed_total` at
an admissible start. Partial correctness gives divergence membership in
the identical source outcome sets. Total correctness excludes such a stream.

## Boundaries

The [finite adapter](../MixedScheduler/README.md) supplies the pending-node
relations, byte semantics, race detectors, nominal exits and source postconditions.
The raw graph retains typed requests, the one-shot thread protocol and mutex
owner checks. Allocation and free are source operations outside its byte
fragment. A whole-program compiler would also need rules for unsupported
nodes, addressability and protocol progress. The single protecting mutex is
a sufficient syntax rule. Direct CSL typing alone does not establish that rule.

The infinite comparison preserves ticks, replies and projected bytes.
Buffered synchronization drains the issuer and any publishing thread.
An arbitrary execution need never globally drain. Pure propagation without
infinitely many scheduler ticks is outside the model. Replay through SC may
change timestamps and flush choices. No fairness, hardware implementation,
or equality of source and target histories follows. In particular a lone
bottom tree diverges in both source machines without any first Sail tick.

The [RA bridge](../../../../../../docs/ssa/guides/ssa-ra-model-bridge.md)
uses the pinned pool. Krishnaswami’s later
[revision 418a92e](../../../../../../docs/ssa/guides/ssa-krishnaswami-dec16.md)
has a designated scheduler and exclusive `SSA.RAV` histories with positive
timestamps, singleton replacement on write and stale-read faults. Transfer
would need a separate step simulation preserving currency, freshness and fault
observations, plus a progress argument for that scheduler.

## Reproduce

```sh
root=Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Thms
make check CHECK_TARGETS=+$root
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-infinite-scheduler/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-mixed-scheduler/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-infinite-scheduler/Audit.lean
lake env leanchecker --fresh $root
```
