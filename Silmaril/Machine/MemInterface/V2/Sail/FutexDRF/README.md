# Plain data protected by the Sail futex lock

**Neel Krishnaswami** wrote *ssa-v2* and its concurrent calculus.
See the [source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The [integration guide](../../../../../../docs/ssa/ssa-v2/integration.md)
asks how Sail’s behavior and race ladders apply to mixed operations.
The results here are new Silmaril proofs about the **Sail handlers**.
They leave the pinned SSA calculus and its source proofs unchanged.

## Which comparisons already hold?

[ExtensionSimulation](../ExtensionSimulation/README.md) proves
`ww_ladder`, `conflict_iff` and `drf_iff` for four profiles.
The memory in these theorems is an arbitrary partial byte map.

* [Abstract mutex](../Mutex/README.md) uses out-of-band keys. The
  byte-wise discipline `ProtectedOffers` suffices for `protected_iff`.
* [Futex](../Futex/README.md) alone supplies no happens-before edge.
  Reserving comparison words against ordinary stores suffices for the
  forward TSO simulation. A pending store can make TSO and RA disagree.
* [Atomic words](../AtomicWord/README.md), alone or with futexes, use
  release/acquire operations on four **shared heap bytes**. The ladder
  excludes overlapping plain reads and writes. An ordinary byte store
  can break RA coherence even if the TSO store has drained.

The [counterexamples](../ExtensionSimulation/Race/Litmus/Thms.lean)
`wait_checked_gap` and `update_checked_gap` survive both UB policies
in a single thread. `mixed_fault` shows why reserving words does
not by itself protect data. The existing `WithFutex.fragment_iff`
needs no data protection because its control makes no plain offers.

The [limits and counterexamples](Limits/README.md) show why plain
**loads** of reserved words also matter. They prove a general
prior-store condition for absent bytes and give two clients with
identical clean executions but different reachable program faults.

## A local check for programs with payload accesses

Use [`Discipline a pc P`](Defs.lean) for a single-thread graph `P`.
The function `pc` reads the phase in
[`AtomicWord.WithFutex.Call`](../AtomicWord/WithFutex/Defs.lean)
from the thread’s local state. Check three kinds of transition.

1. Private computation preserves membership in the held phase. It
   can, for example, restart a completed lock cycle.
2. Every ordinary offer with an observable reply starts and ends
   held. Its entire byte range avoids the one reserved word at `a`.
   This includes tentative replies that memory cannot produce.
3. Every API offer follows the existing call relation at `a`.

Start with no holder. Interleave the graph over any thread type with
decidable equality. No word initialization, initial data mapping,
bound on retries or proof about the other threads’ schedules is required.

| [Declaration](Thms.lean) | Conclusion |
| --- | --- |
| `separated` | The graph meets the combined profile’s reservation condition. |
| `no_fault` | No reachable race at issue, for either policy on any machine. |
| `replay` | Every finite prefix, even before TSO drainage, replays on SC with the same mixed word and control. Enabled threads stay enabled. |
| `history` | At most one holder. Its thread channel sees all preceding plain accesses. |
| `runs_iff`, `checked_iff` | Defined runs and all six checked interpretations agree with defined SC on the given word, control endpoints and final partial heap. |

The [ownership proof](../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Ownership.lean)
uses the actual old value. Only a successful acquisition reading zero
takes ownership. An acquire exchange that reads nonzero marks contention
and can import a release **without** taking ownership. A failed CAS gives
no acquire. Unlock releases before any wake. In the
[monitor proof](../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/History.lean)
the current holder sees every earlier mark. Between owners the word
channel sees them all. Wait, wake and either kind of resume preserve
this fact. The [transport proof](../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Transport.lean)
uses the existing mixed prefix replays on the entire word.

The [mutex comparison](Projection/README.md) turns these mixed
observations into defined executions of the abstract lock on the
payload heap. It rules out stale loads after a handoff and exhibits
the failure of reverse inclusion for an unmapped lock word.

## Observation boundary

An actual schedule respects the handler, parking gates and FIFO steps.
The observation hides private and environment ticks. A defined TSO
observation requires drainage. A fault witness only needs a clean
actual prefix and a ready racing offer. [One reachable fault](../ExtensionRace/Defs.lean)
admits **every** queried observation from the same start. Checking
only the queried word for races cannot establish `no_fault`.

[Control.Observes](../Control/Defs.lean) includes successful standalone
loads, stores and MFENCE. A raw read error has no such event. An
absent byte can disable a read or a word comparison. A store can
create a missing byte. In contrast, a wait mismatch is a visible
reply, and a failed CAS returns the old value. An initially missing
lock word may rule out acquisition entirely. Race freedom guarantees
neither a reply nor termination.

The theorem is for the single shared lock discipline above. It gives
no liveness, fairness or syscall-error model, no source-to-byte
permission inference, and no Linux, pthread or glibc verification.

## Reproduce

The [two-thread example](Handoff/Thms.lean) starts with only the
lock word at bytes 4–7. The first owner writes byte 0 while the
second thread is parked. After release, wake, resume and a successful
retry, the second owner reads 1. The client permits other schedules
and accepts every read reply at the control level.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Thms
make check CHECK_TARGETS='+Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Thms'
```

Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open AtomicWord.WithFutex (pcs)
open ExtensionRace.WithFutex (profile Checked)
open FutexDRF.Handoff

example : start 0 = none := absent

example (b : RaceLadder.Model) (p : RaceUB.Policy) (q es u) :
    Checked b p client.interleave (pcs .start .start) q start es u ↔
      ExtensionRace.Runs (profile Bool .sc) client.interleave (pcs .start .start) q start es u :=
  FutexDRF.checked_iff discipline (by simp [FutexDRF.Unheld, pcs])

example : ∃ u, Checked .ra .conflict client.interleave
    (pcs .start .start) (pcs .done .held) start (Visible.events (schedule 1)) u := by
  obtain ⟨u, _, _, run⟩ := handoff
  exact ⟨u, run .ra .conflict⟩

#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.checked_iff
```
