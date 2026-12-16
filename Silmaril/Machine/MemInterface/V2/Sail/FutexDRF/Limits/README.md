# Which mixed accesses and errors does the Sail ladder cover?

**Neel Krishnaswami** authored *ssa-v2*, including the concurrent
calculus. The [public notice](../../../../../../../NOTICES/KrishnaswamiSSA/README.md)
records the pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril theorems and counterexamples for the
[Sail integration question](../../../../../../../docs/ssa/ssa-v2/integration.md).
All examples run the existing combined atomic-word and futex handlers.
They do not change the language, its instruction replies or the definition
of a program fault.

## An absent byte can become present

For arbitrary combined clients, [`earlier_store`](Thms.lean)
says that an actual load, atomic operation or wait comparison covering
an initially absent byte requires a **strictly earlier plain store**
covering that byte. This includes failed CAS and mismatching waits.
Wakes need only the key. See [`needs` and `supplies`](Defs.lean).
If no store covers the byte, `unmapped` also preserves its absence
in any observable final heap. No separation or race-freedom premise
is required. These facts concern actual finite prefixes, including
undrained TSO prefixes. A prior issue alone need not make a byte
visible to another thread.

The [byte proof](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Limits/Bytes.lean)
tracks shared memory and every FIFO on TSO. On RA the latest
timestamp at an untouched hole stays zero, and a load source
cannot exceed it. Word updates require the full previous word.
The [prefix argument](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Limits/Holes.lean)
cuts just after the event of interest.

## A raw error and a fault at issue are different observations

The [raw bridge](../../../X86/Bridge/Thms.lean) provides
`scHandler_read_abort` for an absent source byte and
`xTsoHandler_read_abort` for a hole in the issuing thread's overlay.
Both preserve the state. `raw_abort` gives the SC error from one hole
in the span. `no_error` excludes that reply from the plain part of
**every** [race profile](../../ExtensionRace/Defs.lean). The successful
request vocabulary has no such event. The futex protocol’s visible
comparison mismatch and the atomic protocol’s failed CAS remain
ordinary outcomes of their respective APIs.

Consider [`holeClient accept`](Defs.lean). Only the four lock
bytes at 4–7 exist initially. One thread takes the lock and writes
byte 0. The other bypasses the lock and tries to read bytes 0–1.
Byte 1 is still absent. Both control graphs allow an error reply.
Only one graph also offers success.

| Control offers for the load | Actual schedules | Writes-only UB | Full conflict UB |
| --- | --- | --- | --- |
| Error only | Cannot advance through the read | Defined SC outcomes | Defined SC outcomes |
| Error or success | Same reachable prefixes | Defined SC outcomes | Every observation from this start |

The [quantifier proofs](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Limits/Issue.lean)
apply on SC, TSO and RA.

* `actual` transfers **every** visible prefix in either direction with
  the same endpoint. All are conflict-clean. State 3 is unreachable.
* `issue_iff` decides **existence of a first racing offer** from the
  start. The last reply need only be a tentative success. Its overlap
  at byte 0 triggers the monitor even though byte 1 prevents success.
* `hole_checked_iff` characterizes **every queried observation**,
  including words unrelated to the fault witness.

Thus even equality of all actual prefixes, with every prefix clean,
does not imply equality under conflict UB. A compilation preserving
only validated replies can change program faults.

## Why separate ordinary loads too?

The existing [forward simulations and race ladders](../../ExtensionSimulation/README.md)
use different guards. `Allowed` permits ordinary loads of reserved
words. The combined `Separated` guard excludes those loads as well
as stores. Two distinct risks justify these exclusions.

* For **stores**, the existing
  [`update_checked_gap` and `wait_checked_gap`](../../ExtensionSimulation/Race/Litmus/Thms.lean)
  exhibit split RA stamps and a TSO comparison before drainage.
* For **loads**, [`aliasClient`](Defs.lean) runs a successful CAS
  changing the word from 0 to 1. A different thread reads its low
  byte by an ordinary load. The graph orders these two instructions
  but contains no transfer of visibility to the reader.

[`alias_safe`](Thms.lean) excludes every reachable plain-data race.
`alias_allowed` verifies the forward guard on the stale word.
[`alias_gap`](../../../../../../Proofs/Machine/MemInterface/V2/Sail/FutexDRF/Limits/Alias.lean)
constructs an RA read from timestamp zero and rules out that
same observation under SC **even with full conflict UB**, for every
final heap. `alias_not_separated` excludes any static reservation
meeting the two-way comparison's guard. This refutes the unguarded
RA-to-SC diagonal and DRF–SC implication for this monitor. It makes
no claim about a language-level policy for mixed atomic/plain races.

For the positive results see [protected mixed clients](../README.md)
and [one-way comparison with the actual mutex](../Projection/README.md).

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Thms
make check CHECK_TARGETS='+Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Thms'
```

Save as `LimitsClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true LimitsClient.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open ExtensionRace.WithFutex (profile sync Checked)
open FutexDRF.Handoff (start)
open FutexDRF.Limits

-- No concrete execution reaches state 3. Full UB admits even the empty word there.
example (b : RaceLadder.Model) :
    Checked b .conflict (holeClient true) 0 3 start [] start ∧
      ¬ Checked b .writesOnly (holeClient true) 0 3 start [] start := by
  refine ⟨hole_checked_iff.mpr (.inl ⟨rfl, rfl⟩), fun h => ?_⟩
  rcases hole_checked_iff.mp h with ⟨_, bad⟩ | ⟨_, run, _⟩
  · cases bad
  · exact (by decide : ¬ 3 ≤ 2) (actual run).1

-- The aliasing counterexample is a defined RA behavior.
example : ∃ u, ExtensionRace.Runs (profile Bool .ra) aliasClient 0 2 start stale u ∧
    ¬ Checked .sc .conflict aliasClient 0 2 start stale u := by
  obtain ⟨h, no⟩ := alias_gap .writesOnly
  exact ⟨_, (ExtensionRace.checked_iff_of_no_fault alias_safe).mp h, no _⟩

#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.earlier_store
#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.hole_checked_iff
#print axioms Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.alias_gap
```
