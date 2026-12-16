# Sail requests at Neel Krishnaswami's concurrent SSA scheduler

**Neel Krishnaswami** authored *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. His terms, trees, heaps,
nominal outcomes, scheduler and typing judgments enter via the
[RA model bridge](../../../../../docs/ssa/guides/ssa-ra-model-bridge.md).
That guide and the [source notices](../../../../../NOTICES/KrishnaswamiSSA)
record provenance. The Sail interpretation, simulation, SC replay and
read example are new Silmaril work. No upstream corrections are made here.

## Result

Import [SchedulerRA.Thms](SchedulerRA/Thms.lean). Names below are relative to
`Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA`.

* `program root` uses the actual source scheduler as Sail control.
  `Issue` takes a pending read or write from a thread's tree and applies
  its continuation to the number returned by the load or to unit.
  `schedule` recovers these turns from the typed control graph.
  `realize` builds the typed requests when addresses fit in 64 bits.
* `execution` advances Krishnaswami's histories and thread views using
  the same timestamps. `turn_step` and `erase` show that the labelled
  witnesses are genuine steps and runs of `SSA.RAModelBridge`.
* `runs` lifts finite SC, drained TSO and RA behaviours, preserving
  the whole word, source pool and final heap. It requires mapped
  accesses or source fault freedom. A failed address check in a
  pending source node would itself be a source fault.
* `correct_iff` proves all three Sail bases equivalent for a correct
  source. The certified pool's visibility invariant bounds the latest
  timestamp by the acting thread's view at every pending access. A load
  therefore returns the coherence-last byte, and a store becomes latest.
  The reverse direction uses the existing Sail memory ladder.
* `exit_post` and `exit_out` give the framed source postcondition
  up to renaming and membership in the actual source outcome set.
  `completion` applies source totality to the residual configuration.
  This completion may use operations beyond the Sail data fragment.
* `read_exits` instantiates the bridge on an open, intrinsically
  sorted `CTm.op` region. For any 64-bit address and byte, the main
  thread returns that byte as a number with the same singleton heap.

For a closed region use `SSA.RAModelBridge.typed_correct` or
`valid_correct` with an initially embedded heap. Pass the resulting
`Correct` to `correct_iff`, `exit_post` or `exit_out`. The
`startAt` memory premise is reflexive. For `completion` use
`typed_total` or `valid_total`. Their own typing, precondition,
initial visibility and frame hypotheses remain in force.

## Contract and limits

[Definitions](SchedulerRA/Defs.lean) use natural-number names, the
user's chosen main-thread ID and the upstream `Pool.tid` convention.
A finite source heap must agree everywhere with the partial Sail heap
under the injection of bytes into `Val.num`. The memory starts with
only initialization messages. The per-address source clock equals the
Sail maximum. On mapped cells the simulation matches all stored data
and release views, and on unmapped cells it preserves absence.
Globally fresh Sail timestamps are fresh at each source location.

Only successful ordinary one-byte accesses issue. This is a restriction
of the scheduler to data turns. It creates no names or threads and
contains no free, allocation, ghost operation, fork, join, mutex, fence,
atomic, mixed-width or exception step. It can begin at an existing
thread pool. It does not assert liveness of a restricted client, equality
of arbitrary source and Sail behaviours, or transfer of divergence.

Source faults and Sail races are distinct predicates. `checked_iff`
requires separate absence of reachable Sail race faults for the policy
in question. Certification alone is used for value visibility, without
claiming equality of the two fault tests. For the two race detectors on
ordinary byte traces see [DialectBridge](DialectBridge.md).

## Checking

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Thms
```
