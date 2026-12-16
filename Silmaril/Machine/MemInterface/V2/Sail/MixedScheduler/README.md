# Mixed Sail turns at Neel Krishnaswami’s SSA scheduler

**Neel Krishnaswami** wrote *ssa-v2*, including the scheduler, concurrent
separation logic (CSL), standard lock program and its typing and totality
proofs. This topic uses revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md).
The Sail adapter, byte permission rule, buffered profile, simulations and examples
below are new Silmaril work. The pinned port is unchanged.

## Result and example

[Thms](Thms.lean) exports `Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler`.
For a finite mixed word, `checked_iff` gives the same word, both control
endpoints and final byte heap under SC, synchronized RA and the drained TSO
profile, for either race policy. `runs` constructs a matching execution of
the pinned pool and the [RA bridge](../../../../../../docs/ssa/guides/ssa-ra-model-bridge.md).
At an exit, `exit_post` gives the actual scheduler exit and the framed post
up to renaming of private names.

```lean
import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Thms

open Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

example (childFirst : Bool) :
    ∃ B, (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run lockStart.pool)
      SSA.Heap.empty B (.num childFirst.toNat) SSA.Heap.empty := by
  obtain ⟨k, j, st, names, c, d, e, alloc, initial, sail, joined, path, ctrl,
    heap, free, empty, ra, pinned⟩ := locking_runs childFirst
  exact ⟨{1} ∪ names, pinned⟩
```

In [`locking_runs`](Locking.lean), `Std.prog2` allocates address 1 with value 0.
The parent creates a mutex and forks. The child writes 1 and the parent reads,
each under the mutex. The parent reads 0 if it goes first and 1 if the child
goes first. The child finishes, the parent joins, destroys the mutex and frees
the cell. Allocation and free are source steps surrounding the Sail word.
The proof adapts the tree analysis of the
[whole-cell examples](../../../../../../docs/ssa/guides/ssa-typed-memory.md).
Here the same witnesses carry typed x86 byte requests, a real Sail protocol
run on each base and a labelled bridge path. Both outcomes are exhibited.
The theorem does not enumerate all schedules.

## Proof index and hypotheses

| Pinned source or preceding work | Public entry points | What the proof needs or gives |
| --- | --- | --- |
| `notes/concurrent/model.md` §5.5, `lean/SSA/Thread/{State,Pool,Run}.lean` | [`Local`, `Issue`](Defs.lean), [`Turn`, `Path`](Trace.lean), [`erase`](Steps.lean) | Match pending nodes and apply their continuations. Reserve fresh names through join and destruction. Every source step is both a bridge step and a pinned `PoolStep`. Finish only acknowledges an ended tree. |
| [SchedulerRA](../SchedulerRA.md), [RaceUB](../RaceUB.md) | [`prepend`, `realize`](Realize.lean), [`runs`, `protocol_iff`](Runs.lean) | Build typed requests from source issues, permission transfers and protocol readiness. Replay requires a well-formed source memory, reserved heap support, exact byte agreement and live accesses or source fault freedom. |
| New ownership rule | [`overlap_hb`](Order.lean), [`permissions`, `clean_word`, `no_fault`](Safety.lean) | An offered access must own every covered byte, even for a tentative reply. A permission can stay or follow a successful synchronization edge. Every overlapping pair is ordered, including two reads. Neither detector reaches a first race. |
| Ordinary Sail clients with a protecting mutex per byte | [`LockDiscipline`](Protection.lean), [`mutex_transfer`, `mutex_no_fault`, `mutex_ra_iff`](Mutex.lean) | An inductive invariant requires each memory offer to hold its bytes’ designated mutexes. The actual protocol owner table then supplies every permission path. This rule also works on control graphs without a permission field. |
| `notes/concurrent/proofs-safety.md` K2 and closed λ_lab contracts | [`checked_prefix`, `exit_post`, `completion`](Contracts.lean) | A bridge `Correct` certificate discharges mapping and yields a certified fault-free residual with equal source outcome sets. `Total` also excludes residual pool deadlock and supplies a completion in both source machines. |
| `lean/SSA/Std/ExampleLock.lean` | [`word_permissions`, `word_lifecycle`, `word_bytes`](LockProtocol.lean), [`locking_runs`](Locking.lean) | Compose both orders with `RAModelBridge.lock_total`, using `Pool.tid` for the real child name and 0 for the parent. |
| Waiting versus failing a check | [`acquire_wait`, `join_wait`, `missing_join`](Pending.lean), [`blocked`, `fault`](Runs.lean), [`bad_lock`](Failures.lean) | A held mutex or running child disables one issuer. Pool blocking needs `PoolStuck`. An invalid join or destruction of a held mutex faults the source. `bad_lock` exhibits global blocking and fault in two sorted regions after the same successful acquisition. |

The [public clients](../../../../../../tests/ssa/sail-mixed-scheduler/Client.lean)
apply `SSA.RAModelBridge.typed_correct` to a direct `CDerOn` derivation with
`CRule.NoEqEffect`, visible owned heap, frame split and initial obligations.
They also use `SeparationInstitution.ReleaseAcquire.closed_partial`,
`closed_total` and `Runs.initial` on institutional regions. Total correctness
requires discharged obligations. The contract applies to a given checked prefix.
It does not produce that prefix. CSL safety alone is no proof that every
uninstrumented Sail offer owns its bytes.

## Observation limits

- Source replay covers mapped numeric single-byte loads and stores at 64-bit addresses,
  one-shot spawn/finish/join and owner-checked mutex operations. Lock creation
  and destruction are private scheduler ticks without Sail happens-before edges.
  Silent ticks cannot transfer permissions. The example reserves the byte for
  the fresh mutex in advance. Detach, logical operations, RMWs and allocation
  are outside the visible word.
- [`buffered`](Models.lean) allows independent FIFO flushes. Synchronization
  drains the issuer and any publishing thread. Endpoints have empty buffers.
  [`tso_replay`](Buffer.lean) tracks each byte in its sole owner's buffer.
  No hardware fence implementation is asserted.
- [`replay`](Replay.lean) goes through SC. It may use different timestamps
  from a Sail RA witness. Spawn and release publish views, join and acquire
  collect them. There is no identity theorem for histories, scheduler choices
  or infinite traces. A source completion can leave the Sail fragment.
- A rejected request need not witness a source fault or global deadlock.
  Sail race UB, pinned scheduler faults and blocking have separate predicates.
  The result does not compare all unguarded source behavior with this graph.
- Krishnaswami’s later `418a92e` [history and scheduler development](https://github.com/hiloopai/silmaril-lean/pull/12524)
  uses `SSA.RAV`, positive timestamps and a stale-read fault. This topic
  targets the pinned pool and `SSA.RAModelBridge`. No transfer to `RAV`
  is asserted.

## Reproduce

```sh
root=Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Thms
make check CHECK_TARGETS=+$root
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-mixed-scheduler/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/sail-mixed-scheduler/Audit.lean
lake env leanchecker --fresh $root
```
