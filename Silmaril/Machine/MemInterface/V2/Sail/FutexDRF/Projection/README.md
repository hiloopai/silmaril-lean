# From the Sail futex lock to an abstract mutex

For a client satisfying [the local control discipline](../README.md),
every finite checked observation of the concrete lock gives a **defined
execution** of Sail’s [nonrecursive mutex](../../Mutex/README.md).
Either race policy and any of SC, drained TSO and RA may be used at the
source. Any of the three machines may be used at the target.

**Neel Krishnaswami** authored *ssa-v2*, including the concurrent
calculus and lock examples, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`
([public notice](../../../../../../../NOTICES/KrishnaswamiSSA/README.md)).
These are new Silmaril comparisons between Sail handlers. They address
the [integration question](../../../../../../../docs/projects/compilers/ssa-v2/integration.md)
without modifying the pinned calculus or claiming compilation of a
source program.

## What moves across the comparison?

The [three maps](Defs.lean) retain local control states, including the
phase at which the finite prefix ends.

| Map | Effect |
| --- | --- |
| `emit` | Keep all ordinary events. Emit lock when fast CAS or the slow exchange reads zero. Emit unlock at release. Hide the other API events. |
| `payload` | Mask the four bytes of the implementation word as absent at both endpoints. Keep all other bytes, including holes. |
| `mutexClient` | Keep the graph’s private steps and plain replies. Guess API replies. Entering or leaving the held phase requires a successful mutex transfer. Other internal operations become private steps. |

These maps apply to **mixed executions**. The
[forgetful functor](../../Extension/README.md) instead restricts a
handler to the original requests and keeps the entire joint state.

[The public theorems](Thms.lean) are in `FutexDRF.Projection`.

* `to_mutex` constructs the SC execution and identifies the actual
  mutex owner with the holder in the concrete control.
* `protected_offers` proves protection of every byte on **all** abstract
  SC prefixes, including prefixes with infeasible guesses. This is
  enough for the existing `ExtensionSimulation.Mutex.protected_iff`.
* `refines` gives a defined abstract observation in any target profile.
  Use `ExtensionRace.base_to_checked` to add either policy there.
* `publication` gives `Execution (Mutex.ByteStep i)` for any byte
  outside the lock. It relates the initial and final optional byte.
  Every intervening load covering that byte returns the most recent
  preceding store, or its initial value.

First [replay the entire concrete observation](../Thms.lean) on SC.
The [step proof](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Projection/Steps.lean)
then checks each original command and maps hidden API effects to silent
ticks. The extra acquire in a slow exchange that reads nonzero is
absent from the abstract monitor. [Separate proofs of protection](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Projection/Protected.lean)
justify comparing the two handlers. No equality of their synchronization
histories or of weak-memory timestamps is needed.

## Why only one direction?

For the [contended example](../Handoff/Thms.lean), `projected`
computes five visible events. `forced_load` excludes every stale
reply to the load after handoff, even when the writer created a byte
that was initially absent.

A hole in any **lock** byte prevents the very first CAS.
`missing_word` characterizes the resulting checked observations
exactly. Yet `abstract_acquire` can take the free abstract mutex.
Consequently even finite behavior inclusion in reverse fails in general.
The target does not implement the concrete parking gates. No preservation
of waiting, deadlock, fairness or divergence is claimed.

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Thms
make check CHECK_TARGETS='+Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Thms'
```

Save as `ProjectionClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ProjectionClient.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open AtomicWord.WithFutex (pcs)
open FutexDRF.Handoff FutexDRF.Projection

example (b : RaceLadder.Model) : ∃ u, u 0 = some 1 ∧
    ExtensionRace.Runs (ExtensionRace.Mutex.profile Bool b)
      (mutexClient key id client).interleave (pcs .start .start) (pcs .done .held)
      (payload key start) ((Visible.events (schedule 1)).filterMap emit) (payload key u) := by
  obtain ⟨u, val, _, h⟩ := handoff
  exact ⟨u, val, refines discipline (by simp [FutexDRF.Unheld, pcs]) (h .ra .conflict)⟩

example (b p q u) : ¬ ExtensionRace.WithFutex.Checked b p client.interleave
    (pcs .start .start) q start (Visible.events (schedule 0)) u :=
  fun h => (by decide : (0 : BitVec 8) ≠ 1) (forced_load h).1

#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.refines
#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.publication
```
