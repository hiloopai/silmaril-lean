# Sail and SSA memory dialects

**Neel Krishnaswami** authored *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[SSA dialect guide](../../../../../docs/ssa/guides/ssa-memory-dialects.md) for
the source correspondence, including the concurrent scheduler and the history
model, and the provenance of the lock and FIFO models. The correspondences
and counterexamples here are new Silmaril proofs. They make no correction to
Krishnaswami's development. The [nominal bridge](NominalRA/Thms.lean)
separately interprets events in his actual `SSA.raMachine`.

Import [DialectBridge.Thms](DialectBridge/Thms.lean). Names below are in
`Silmaril.Machine.MemInterface.V2.Sail.DialectBridge`.
The [definitions](DialectBridge/Defs.lean) translate a common alphabet into
the existing [Sail handlers](RaceLadder/Defs.lean) and
[SSA machines](../../../../SSA/MemoryDialects/Defs.lean).

## What agrees

| Sail observation | SSA observation | Scope of equivalence |
| --- | --- | --- |
| SC and TSO `Runs` | `scObs` and `tsoObs` endpoints with the same control schedule | All common words |
| RA `Runs` | `raObs` endpoint with the same control schedule | Forward on all words, reverse without fences |
| Full conflict `Checked`, any base | Legal successful race or scheduled SSA endpoint | Covered, receptive control, including fences |
| Write/write `Checked` | Legal successful write race or scheduled SSA endpoint | Covered control, fence-free control words for RA reflection |

`runs`, `reflect` and `runs_iff` preserve both Sail control endpoints, the
finite **global issue order**, each reply and the entire partial byte heap.
The SSA thread, mutex and cell-kind tables stay fixed. These are observations
at instruction boundaries. `block_iff` additionally observes completion and
all thread returns via the existing LambdaSSA interpreter.
`base_to_full` embeds every base in SSA's prefix-preserving full UB.

The thread and address sorts are natural numbers. A cell holds one byte.
`sail` and `ssa` preserve the thread, address and byte in each successful
ordinary access. They map MFENCE to the SSA fence. `ready` requires a live
SSA issuer and a mapped non-atomic cell in the initial world. This matters
even for a store since Sail can write an unmapped byte. Actual program words
come from `Control.Observes`, which enforces the Sail address representation,
access kind and successful replies. The abstract event comparison alone does
not check representability. No mixed widths, split atomic operations, RMW,
CAS, exceptions, allocation or mutex transfers occur in the compared word.

## How the execution proofs work

* `sc_path` and `sc_recover` identify a singleton byte store with one heap
  update. `view_eq` matches newest-byte forwarding to SSA's FIFO overlay.
  `tso_path` and `tso_recover` translate propagation in both directions
  while retaining even pending queues. `tso_result` requires drainage.
* `ra_result` matches timestamp zero to the initial heap and timestamp
  `n + 1` to the globally fresh SSA rank `n`. Each issued message has a
  corresponding release. The greatest timestamp at each byte gives the
  endpoint, even if issue and modification order differ. Sail thread and
  release views bound all ranks in the corresponding SSA pasts. Without
  MFENCE every positive bound is attained, which gives `ra_recover`.
* `fence_gap` checks the word store one, writer fence, reader fence, read zero
  at the same cell. Sail exchanges views through MFENCE. SSA RA imposes no
  such cross-thread order. Both race detectors still treat fences as local.
  The counterexample concerns the displayed schedule and replies.

## Race semantics and completion

`clean_iff` and `first_iff` compare the online occurrence detector with the
SSA happens-before test. On these words overlap is equality of addresses
and only same-thread order prevents a race. Read/read never conflicts.
Acquiring a data message does not itself suppress ordinary races.

`covered` checks **all** control prefixes including unserviced offers.
`fault_bad` turns a first racing offer into some legal successful race.
For full conflicts it replays a clean prefix in SC and may change the
triggering read reply. `receptive` permits that change at the last
instruction without restricting branches afterwards. For write/write the
trigger is a store. TSO can enqueue it without draining. RA can choose a
fresh rank above the finite history and the writer's view.

`bad_fault` reflects the successful race. For full conflicts only the
conflict-free prefix must replay in SC, so the fence restriction drops out.
`checked_iff` characterizes whole-program may-UB. Its `bad` disjunct
selects a legal feasible racing prefix independently of the final word.
`bad_allows` discharges the UB branch of SSA's actual `allows`.
`checked_allows` covers defined executions too. The client supplies a
legal synchronization suffix that ends the live threads in SC. The proof
transports that suffix to TSO or RA preserving the heap. This separates
SSA's all-threads-stopped observation from a finite Sail prefix.

`writers_fault` executes two LambdaSSA store blocks. `completion_gap`
shows that their reachable fault releases even the empty word with a
changed heap in Sail. SSA `Observations.completed` preserves the prefix
through a racing request, so it rejects this observation. No fairness,
infinite-execution or whole-language equivalence is asserted.

## Checking

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Thms
```
