# Memory dialects for Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** authored [SSA v2 and its concurrent calculus][upstream].
The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`
(tree `f608b75ea0f8c34a7a320e0a0e6316d376f73f3f`). The whole-cell
machines, race policies, refinements, separation rules and litmus proofs in
this topic are new Silmaril work. They introduce no correction to the source.

## Result

For finite observations from the same world, the inclusions are

```text
       SC  ⊆       TSO  ⊆       RA
        ↓           ↓           ↓
    WW(SC) ⊆   WW(TSO)  ⊆   WW(RA)  ⊆   fullUB .
```

WW makes an unordered ordinary write/write pair undefined. Read/write
behavior on this row comes from the indicated base machine. In `fullUB`
a read/write pair in either order is also undefined. Two reads never
trigger either policy. All the arrows have separating examples. Applying
full conflict UB to **any** of the three bases gives exactly `fullUB`.

Import [`Silmaril.SSA.MemoryDialects.Thms`][api]. Names below are
relative to `Silmaril.SSA.MemoryDialects`.

| Result | Declarations |
| --- | --- |
| Base row, including feasible prefixes | `sc_le_tso`, `tso_le_ra` |
| Vertical arrows and mixed row | `Observations.base_le_ww`, `ww_sc_le_tso`, `ww_tso_le_ra`, `ww_ra_le_full` |
| Common top | `full_tso_iff`, `full_ra_iff`, `Observations.completed_of_safe` |
| Individual paths | `embed_path`, `drain_path`, `tso_to_ra`, `raceFree_simulation`, `raceFree_drained`, `raceFree_finishes`, `raceFree_ra` |
| Whole-program may-UB | `allows_sc_tso`, `allows_tso_ra`, `allows_ra_full` |
| Ownership | `Owns.raceFree`, `Owns.full_iff`, `owned_allows`, `Triple.frame`, `Triple.sc_sound`, `Triple.tso_sound` |

## What the ladder compares

[The interface][ladder] separates feasible logs from returned endpoints.
A log is a finite word in **global issue order**, with thread IDs, cell
addresses, values, allocation choices, CAS success bits and control actions.
An endpoint is a `World`, including the entire partial heap, thread and
mutex tables and fixed cell kinds. A finite path need not end the program.
The library's `Labelled.Finishes` additionally requires that all threads
have ceased running, including detached children.

* `scObs` observes the SC world. `World.replay?` decides replay of a
  prescribed word, with correctness theorem `replay_iff`.
* `tsoObs` starts with empty queues. Internal flushes are invisible.
  Prefix feasibility permits pending stores. Heap observations require
  drained queues. `drain_path` proves that every reachable finite prefix
  admits a silent extension to such a state. It makes no fairness claim.
* `raObs` starts with no ranked writes. The initial heap supplies the
  initial messages. `History.Endpoint` reads the modification-order
  maximum at each address. `History.reachable_finite`, `History.endpoint_exists`,
  `History.reachable_valid` and `History.Endpoint.unique` give existence
  and uniqueness for each reached history state.

There are three ways to report UB. Choose the one that fits the client.

1. `checked` tags a feasible path with `Silmaril.UB`. The endpoint is
   returned exactly when no race occurred. `concurrent` uses SC with
   the full policy. See `checked_ok_iff` and `checked_ub_iff`.
2. The diagram uses `Observations.completed`. Keep the base observations.
   In addition, take a feasible prefix through its **first** racing
   request. Preserve the log strictly before it and the request itself.
   The triggering load may report any value. Permit any suffix and
   endpoint, even an infeasible continuation. The trigger must have some
   successful execution in the base. An invalid address alone cannot
   trigger UB. This convention is essential when a racing RA load
   would have returned a different value in SC.
3. `allows` takes a client predicate on legal prefixes. One legal,
   feasible racy prefix makes every final word and outcome admissible
   for that start. Otherwise only legal `Finishes` observations count.
   The base-to-base implications need no client premise. For the last
   implication `allows_ra_full` assumes `AdmitsRequests`. The client
   must accept each prefix through issue with any alternative reply to
   that last load. It may branch on the reply afterwards.

## Cells, synchronization and happens-before

[The machines][machines] use natural numbers in separate address, mutex
and thread namespaces. Values are parametric with decidable equality.
Overlap means address equality for a single indivisible cell. Allocation
initializes a fresh unmapped address atomically. It can choose any such
address. There is no deallocation. With an arbitrary initial heap,
allocation progress requires a free slot. Ordinary reads and writes
require mapped ordinary addresses. CAS requires an atomic address and
compares against the current shared value. It reports success exactly
on equality and changes the value only on success. The fixed kind
map prevents mixing CAS with ordinary accesses at an address.

`Control.initial` starts thread 0 without a join handle. Fork creates
a fresh running child. Finish ends the issuing thread. A join consumes
an ended child's handle. Detach consumes the handle without waiting.
Only live threads issue instructions. Names cannot be recycled.
Mutexes are nonrecursive and record the owner. Release requires ownership,
and destruction requires a free lock. `Control.step` distinguishes
waiting on a held mutex or running joinable child from a fault such as
an invalid handle or release by a non-owner. Only successful actions
extend a path. There is no progress guarantee or implicit unlock at exit.

[Happens-before][race] uses positions in the log. `Flows` retains the
past on a holder or carries it across an intervening directed link.

| Action | Direction |
| --- | --- |
| Fork | parent to child |
| Finish, join | exiting thread to result slot, result slot to joiner |
| New lock, release | thread to mutex |
| Acquire, destroy | mutex to thread |
| Fence, detach, allocation, CAS, ordinary accesses | no cross-thread edge |

Thus an earlier access is ordered before a later one if its past can
reach the later thread. `Flows.self` and `distinct_of_unordered` exclude
same-thread races. Neither schedule order nor reading a release message
constitutes synchronization for the **ordinary race test**. CAS has SC
atomicity without an implicit publication protocol for ordinary data.
Use explicit synchronization to transfer those cells. Allocation and
CAS do not participate in ordinary races. `flows_iff` and `raceFree_iff`
verify the executable check against the path and pair definitions.
`firstRace_iff` locates a first bad prefix and `Race.append` shows that
later synchronization cannot repair it.

## How the simulations work

SC updates one shared heap in issue order. TSO appends each ordinary
store to the issuer's FIFO. A read overlays that FIFO on shared memory
from oldest to newest. Only the oldest store can propagate. Allocation,
CAS and every control operation wait for the **issuing** queue to drain.
`reachable_valid` shows that queued writes belong to live threads and
target mapped ordinary cells.

[RA][history] has no buffers. A store chooses a globally fresh rank,
strictly above every write to that address already known to the thread.
The message releases its entire acquired past, including itself. A load
can choose any issued source at least as recent as its known writes at
the address, importing the source's released past. The initial value is
available only in the absence of a known write to that address. A control
link unions the past of the sender into the receiver. The local fence
has no shared fence view. Initialization and atomic cells live in the
base world, outside the ranked ordinary store history.

* [SC into TSO][sim] flushes each store immediately. For the converse,
  a pending write cannot yet have sent its causal past to another
  thread. On a conflict-free word, foreign threads cannot access that
  cell while the write is pending. `Realizes` matches the SC value to
  the sole pending writer's view. Silent propagation preserves it.
* [TSO into RA][simra] assigns ranks backwards in propagation order,
  then constructs the RA run forwards. At each point a thread can
  access the propagated past and its own FIFO. The proof maintains
  closure of this set under release dependencies. A flush changes which
  releases are available without changing the RA state.
* [RA into SC on conflict-free prefixes][coherence] tracks the causal
  successors of every issued write. The next ordinary access at the
  address must know all previous writes there. It therefore reads a
  maximum or writes above every predecessor. At a first race the same
  request is enabled in SC, allowing the [common-top proof][top] to
  change just the triggering reply.

## Ownership and framing

[Typed requests][logic] have result types `V`, `Unit`, `Nat`, `Bool`
for load, store, allocation and CAS. `Triple` guarantees address safety
and a postcondition for every successful reply. `triple_load`,
`triple_store`, `triple_alloc`, `triple_cas` and `Triple.frame` use
[Silmaril's disjoint store resource][store]. Framing allocation can remove
choices of address. The proof restricts each globally fresh choice to
the smaller heap. `Triple.sc_sound` and `Triple.tso_sound` prove existence
and the postcondition of every issue given a live thread, compatible
cell kind, space for allocation and any required local drainage.

A TSO triple describes the issuer's **view**. `view_enqueue` updates it
immediately while `view_other` leaves foreign views unchanged.
`view_flush` preserves the writer's view. Enqueue and propagation need
not preserve the physical queue. In `Buffered.queues` the entire FIFO
is one exclusive resource slot per thread. `queue_frame` frames the
other slots and `pointsTo_exclusive` rules out splitting the same queue
twice. Even an unrelated pending store prevents release
(`sync_requires_empty`). Transferring an unpropagated points-to fact to
a foreign thread would be unsound.

`Owns` gives a sufficient concurrent discipline. Reserve one exclusive
token per address. An access requires the token, and any subset can move
across a directed synchronization link. Untouched tokens stay in place.
`Owns.full_iff` reduces the entire ladder to SC on certified logs.
An ownership certificate alone does not prove feasibility, absence of
deadlock or that a program maintains a lock invariant.

## Checked examples

See [the litmus theorems][litmus] and [guard regressions][tests].
`Litmus.setup` constructs the three-thread pool from two forks.

| Witness | Observation |
| --- | --- |
| `sb_tso`, `sb_no_sc` | Both loads return zero after their own thread stores. TSO succeeds. SC fails on every shuffle of the two program orders. |
| `split_ra`, `split_no_tso` | One writer, then two observers reading new and old in that global order. Only RA succeeds among the bases. Reordering the observers changes the question. |
| `messagePassing_no_ra` | After reading a published flag, the reader cannot ignore the earlier data store under RA. |
| `full_only` | A racing load reports 42 although only 0 and 1 were available. WW(RA) rejects every endpoint. Full UB admits every endpoint. |
| `ww_only` | Two unordered stores of the same value permit a changed thread table under WW(SC). Even base RA excludes that endpoint. |
| `handoff_owned`, `handoff_ok`, `handoff_no_stale` | Allocate, publish through a mutex, update in the child and return through join. Completion with value 9 succeeds. A stale child read fails even under full UB. |

## Source correspondence and limits

* Krishnaswami's [concurrent model §§5.5–5.7][model], [Thread/State][state]
  and [Conc/Mach][mach] separate scheduler actions from the machine and
  ghost obligations. Here `Control.step` provides a labelled protocol
  with explicit owner checks. The source scheduler just records free or
  held and delegates the ownership discipline to the logic.
* [Notes §9][par], [RAState][rastate], [RAMachine][ramachine] and
  [RALock][ralock] describe views, histories, view splitting and lock
  transfer. `History.frontier` represents a finite past by timestamps
  0 for initialization and `rank + 1` for releases. `frontier_support`,
  `source_iff`, `frontier_publish` and `frontier_union` prove finite
  support, the read bound, coordinate update and pointwise maximum.
  These are the numerical ingredients for a bridge to the nominal view
  machine. This topic uses separate name sorts, globally fresh ranks,
  direct atomic CAS and separate initialization. The source uses a
  nominal store, per-location timestamps, allocation messages carrying
  a view and a CAS on a history. No equivalence with that whole machine,
  its [contextual refinements][refine] or its typing judgments is claimed.
* The source discusses [Dvir, Kammar and Lahav][dkl] and credits
  [Gotsman, Berdine, Cook, Rinetzky and Sagiv][locks] for storable locks
  and threads. [Owens, Sarkar and Sewell][tso] describe the FIFO model
  underlying the load/store fragment. These are scholarly antecedents,
  without bundled papers or third-party code in this topic.
* The [Sail V2 RA][sailra] and [race][sailub] developments treat byte
  spans, request admission and machine control. For a MachineIR client,
  use `Request.event` for a typed scalar action and
  `Observations.Included.completed` to lift a proved inclusion on
  feasible prefixes and endpoints. A byte bridge must justify its
  overlap, mapping, atomicity, fence and reply conventions. Expanding
  one atomic instruction into interleavable byte accesses loses atomicity.
  No Sail, MachineIR or other region's internal proofs are imported.

The results concern finite traces. They cover no mixed-size accesses,
weak CAS, memory-order flags, fairness, infinite executions, automatic
program extraction, fractional ownership or adequacy for the full
concurrent calculus.

## Checking

Run from the root with the pinned Lean toolchain and Lake dependencies.

```sh
lake --wfail build +Silmaril.SSA.MemoryDialects.Tests
make check-source
make check
```

To inspect transitive dependencies in a separate Lean file, import the
API and use e.g. `#print axioms Silmaril.SSA.MemoryDialects.full_ra_iff`.
For kernel replay of a single module use
`SILMARIL_REPLAY_MODULE=Silmaril.Proofs.SSA.MemoryDialects.History lake env lean tools/compiler-explorer/Replay.lean`.

[upstream]: https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033
[model]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/notes/concurrent/model.md
[state]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Thread/State.lean
[mach]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Conc/Mach.lean
[par]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/notes/lab-assertions-par.md
[rastate]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Model/RAState.lean
[ramachine]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Model/RAMachine.lean
[ralock]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Model/RALock.lean
[refine]: https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Model/RARefine.lean
[dkl]: https://doi.org/10.1145/3715096
[locks]: https://doi.org/10.1007/978-3-540-76637-7_3
[tso]: https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-745.html
[api]: ../../Silmaril/SSA/MemoryDialects/Thms.lean
[machines]: ../../Silmaril/SSA/MemoryDialects/Defs.lean
[ladder]: ../../Silmaril/SSA/MemoryDialects/Ladder/Defs.lean
[race]: ../../Silmaril/SSA/MemoryDialects/Race/Defs.lean
[history]: ../../Silmaril/SSA/MemoryDialects/History/Defs.lean
[sim]: ../../Silmaril/Proofs/SSA/MemoryDialects/Simulation.lean
[simra]: ../../Silmaril/Proofs/SSA/MemoryDialects/History.lean
[coherence]: ../../Silmaril/Proofs/SSA/MemoryDialects/Coherence.lean
[top]: ../../Silmaril/Proofs/SSA/MemoryDialects/Ladder.lean
[logic]: ../../Silmaril/SSA/MemoryDialects/Separation/Thms.lean
[store]: ../../Silmaril/Logic/Separation/FirstOrder/Defs.lean
[litmus]: ../../Silmaril/SSA/MemoryDialects/Litmus/Thms.lean
[tests]: ../../Silmaril/SSA/MemoryDialects/Tests.lean
[sailra]: ../../Silmaril/Machine/MemInterface/V2/Sail/RA.md
[sailub]: ../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB.md
