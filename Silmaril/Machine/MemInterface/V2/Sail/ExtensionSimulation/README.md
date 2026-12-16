# Simulation of mixed Sail memory and synchronization requests

Every finite SC prefix of the [mutex](../Mutex/README.md),
[futex](../Futex/README.md), [atomic word](../AtomicWord/README.md) and
combined word/futex handlers has a TSO execution. TSO prefixes embed in
release/acquire (RA) under the conditions below. The models use the same
Sail control graph and the original handlers, including their blocking rules.

**Neel Krishnaswami** authored *SSA v2* and *The concurrent calculus*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`
([source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)).
These simulation proofs and counterexamples are new Silmaril work.
They extend the [byte memory proof](../RA.md) and make no correction to
Krishnaswami's calculus.

## Results

Import a theorem header from the table. Names are relative to
`Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation`.
Each `sc_tso` returns a run ending at the embedded SC state, with empty
buffers. Each `tso_ra` returns an RA witness for the **same** initial and
residual control, and the entire globally ordered mixed event word.
If all source buffers have drained, the same witness gives equality of
the final partial memory. No completion or drainage is required to
match a prefix. Thread identifiers need decidable equality.

| Header | TSO → RA precondition | Additional endpoint guarantee |
| --- | --- | --- |
| [Mutex](Mutex/Thms.lean) | None | Equal owners for all keys |
| [Futex](Futex/Thms.lean) | `Allowed words` throughout the word, or `clearRun` for `tso_ra_clear` | Equal slots for all threads |
| [AtomicWord](AtomicWord/Thms.lean) | `Allowed words` throughout the word | All old values, including CAS failures, occur in the word |
| [WithFutex](WithFutex/Thms.lean) | `Allowed words` throughout the word | All old values and equal slots |

`Mutex.sc_ra` and `Futex.sc_ra` need no reservation. For the two
atomic handlers apply `tso_ra (sc_tso h) ok` with the event condition
`ok`. [Futex.Reserved](Futex/Defs.lean) checks control offers,
and `Futex.reserved_events` gives the event condition for every run.

## Which bytes must agree?

Fix a predicate `words` on aligned, nonwrapping four-byte addresses.
[StoreSafe](Futex/Defs.lean) excludes ordinary stores touching **any byte**
of a reserved key. Every compared wait key and every atomic key must
belong to `words`. Ordinary loads, wakes and resumes need no such guard.
An atomic update and a wait may use the same key. These conditions suffice
for forward simulation. A plain-data race policy may additionally require
ordinary loads to avoid these bytes.

* TSO compares a wait against **committed** memory. RA compares against
  `RA.finalMem`, which includes issued writes. The dynamic futex rule
  `ClearWait` checks for overlapping buffered writes by **any** thread
  only when a wait takes place. `clearRun_sub` forgets that guard.
  `sc_tso_clear` embeds SC even if ordinary stores update wait words.
* A TSO atomic operation needs an empty issuer FIFO, even for a failed
  CAS. An RA operation needs a coherent latest stamp across the word.
  Aligned atomic updates preserve uniform stamps. Other threads may
  still have unrelated pending stores. Acquire imports the predecessor's
  publication, release publishes the local view and successful updates
  carry the release sequence. A failed CAS observes the word without
  acquiring or modifying it.
* Both TSO mutex operations need an empty issuer FIFO. RA unlock
  publishes a view on the key and lock imports it. The owner table
  determines whether the ownership transfer is legal.
* Futex comparison and registration take one tick. Pending and selected
  threads cannot take ordinary, atomic or private steps until resumed.
  Propagation can continue. Wake and resume do not exchange views.
  Ordinary RA loads import source views, independently of which edges
  a plain-data race detector counts as synchronization.

## Proof and observation boundary

[Schedule](../../../../../Proofs/Machine/MemInterface/V2/Sail/ExtensionSimulation/Schedule.lean)
numbers FIFO occurrences backwards and replays the finite schedule
forwards using [RA.Simulation](../RA/Simulation/Thms.lean).
An atomic update reserves a clock number ahead of all stores still queued.
The invariant relates the committed heap to RA stamps, each FIFO to
forwarded bytes, and synchronization publications to flushed information.
Environment ticks may disappear. Each matched effect retains the command
and reply used by control. Thread-private ticks remain gated.

The ordinary vocabulary is [Control.Observes](../Control/Defs.lean).
It covers successful standalone loads and stores at arbitrary byte widths
with zero tag bits and MFENCE. Overlap outside reserved words is allowed.
Exceptions, other fences and ordinary locked or RMW requests are outside
this comparison. The separate atomic API supplies its own ordered RMWs.
No private control tick publishes a fork or join view.

[Extension.forget](../Extension/README.md) restricts the vocabulary and
retains the joint state. These results compare **mixed** runs without
erasing any visible events. Erasing an atomic update can change the heap.
Erasing a lock handoff can change the race verdict. The existence of a
matching finite prefix implies neither fairness nor an infinite simulation.
Linux refinement, SSA translation validation and glibc verification remain
outside these results.

## Checked examples

[Litmus.Thms](Litmus/Thms.lean) provides three tests.

* `wait_tso` and `wait_not_ra` separate the models with one thread.
  A byte store is still buffered when a wait for zero parks. TSO can
  drain afterwards. RA already sees the changed byte.
* `update_sc`, `update_tso` and `update_not_ra` show why even drainage
  before a release exchange is insufficient. An ordinary one-byte store
  splits the four RA source stamps and disables the exchange.
* `handoff` transfers the existing two-thread contended word/futex
  execution, including its parking table and final heap.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Thms
```
