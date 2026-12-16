# Race UB for extended Sail memory models

Use this library to compare a client of a synchronization API under SC, TSO
and release/acquire (RA), with either write/write or full plain-data race UB.
It uses the [Sail control handlers](../Control/Defs.lean), the
[extension categories](../Extension/README.md), the
[happens-before detector](../RaceUB.md) and the
[memory-model ladder](../RaceLadder.md).

## Entry points

Import a theorem header below. Its namespace is
`Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace` followed by the topic
name. In each namespace, `profile T b` selects the original extended handler
for `b : RaceLadder.Model`, and `Checked b p P q q' m es u` interprets the
client `P` under policy `p`.

| Header | Readiness and visibility | Input to the race monitor |
| --- | --- | --- |
| [Futex](Futex/Thms.lean) | Compare and register in one step. Pending and selected callers must resume. | Wait, wake and resume leave the history unchanged. |
| [Mutex](Mutex/Thms.lean) | Acquire only a free key. Only its owner may release it. Both TSO operations require an empty issuer FIFO. RA transfers views on that key. | Unlock releases and lock acquires on the mutex ID. |
| [AtomicWord](AtomicWord/Thms.lean) | Use the actual old word and ordering of each RMW. TSO requires an empty issuer FIFO. RA carries the prior release sequence. | Release exchange publishes on the word address. Acquire exchange and successful CAS import. Failed CAS adds no edge. |
| [WithFutex](WithFutex/Thms.lean) | Atomic updates and waits use the same heap. Parking also gates atomic operations. | Only the ordered word operations create edges. |

For example, `WithFutex.ra_to_conflict sep h` takes an RA observation
`h : WithFutex.Checked .ra .writesOnly P q q' m es u` and a proof
`sep : WithFutex.Separated words P`. Its result is
`WithFutex.Checked .sc .conflict P q q' m es u`. The last
[checked example](Checks.lean) applies this to an actual contended handoff,
rules out the fault branch and recovers an SC execution.

## What can fault

The [definitions](Defs.lean) use `Control.Program.run` with the joint
handler, environment and a gate on private ticks. The futex schedulers
coincide with their respective gated originals. In the other two profiles
the gate is always open. A blocked request has no successful event.
Independent FIFO commits can proceed during a wait.

A finite observation fixes the residual control `q'`, the entire word
`es` of tagged plain and API effects, and the final partial heap `u`.
Private computation and environment ticks are hidden. Initial lock and
waiter tables are empty. TSO starts with empty FIFOs and observes a
defined run after drainage. RA starts with zero views and observes
`RA.finalMem`. The caller can separately test completion of control.

`Fault` starts at `q, m` and checks a clean prefix with the actual handler.
The last step only needs a ready thread, an issued left-hand command and a
tentative successful reply satisfying `Control.Observes`. Detection precedes
validation of this reply. Pending TSO stores are allowed. One reachable
fault admits every observation from that start, even if the queried word
differs from the witness.

Only ordinary loads and stores contribute plain byte ranges. One overlapping
byte and absence of happens-before suffice for an unordered pair of writes
under `.writesOnly`. Under `.conflict` a write and a read in either order
also suffice. MFENCE supplies no cross-thread HB edge. An ordinary RA
read's visibility bounds alone supply no race-monitor edge either.

## Synchronization words and protected data

[Reservation](Reservation/Defs.lean) checks every possible plain offer
against every byte in every reserved interval `[addr, addr + 4)`. It also
checks that named atomic and futex operations use allowed keys.
`Reservation.plain_data` carries this condition to all plain effects of
actual runs. The proof obligation is on the client. The raw handlers and
`Checked` do not silently filter out programs that alias the words.

For atomic publication, distinct aligned words have disjoint spans.
Ordinary stores cannot interrupt a reserved word's release sequence.
The [view proof](../../../../../Proofs/Machine/MemInterface/V2/Sail/ExtensionRace/WordViews.lean)
uses the latest word message's release view on each channel and tracks
ordinary data bytes only. It applies the existing
[RA monitor invariant](../RaceUB/RA/Thms.lean) and the
[atomic visibility laws](../AtomicWord/Thms.lean).
`AtomicWord.replay_with_edges` also allows a conservative monitor that
omits some or all word edges. Such a monitor may report extra races.
These profiles use the mutex channel constructor for word addresses in
a vocabulary without abstract mutex IDs. Combining both families of keys
would require disjoint channel names.

For abstract locks, `Mutex.ProtectedOffers` allows a different mutex per
byte. Every access to that byte through the offered request must hold the
same mutex. `Mutex.no_fault` and `checked_iff_of_protected` use the
[ownership and HB theorems](../Mutex/Thms.lean) for either policy.

## Restricting and hiding

[MemoryMaps](Memory/Defs.lean) compares the object of `Extension.forget`
with the original handler via a projection and an initial-state lift. The
lift enables every thread. The forgetful functor itself keeps the whole
joint state. For `P.map (Extension.inl x86Interface A)`, `memory_fault`
recovers the original reachable faults. `memory_checked` recovers
`RaceLadder.Checked` on left-tagged memory words, and `memory_conflict`
recovers `RaceUB.Runs .conflict`. After UB the extended alphabet can admit
arbitrary observations, so the comparison fixes the original alphabet.

Hiding operations of a mixed program needs a separate argument.
`erase_checked` requires no monitor edges and a simulation of every
extra step by zero or more environment steps on the projected state.
`Futex.erase_checked` gives one-way inclusion into `Extension.hide P`,
which guesses replies and may advance blocked control. Erasing a mutex
handoff can change the race verdict. Erasing an atomic update can change
the heap even with an edgeless monitor.

## Transporting the ladder

* [Generic theorems](Thms.lean) give `base_to_checked`,
  `checked_iff_of_no_fault` and `writesOnly_to_conflict` for any profile.
* `Replay M N sync p P q m` preserves the full word, control endpoint and
  readiness of every clean prefix, plus the final heap whenever observable.
  `replay_of_hom` uses an arrow of the **extended** category, with initial,
  final and gate preservation. `fault_mono` and `checked_mono` also accept
  whole-prefix replays that need no single state map.
* [`ww_ladder`](Memory/Thms.lean) composes the SC → TSO → RA WW inclusions
  and the final inclusion into SC conflict UB. Its forward replay
  hypotheses include the extra steps. A TSO wait compares committed bytes,
  whereas an RA wait compares the latest bytes. A pending plain store to
  the word can distinguish these snapshots. The memory-only ladder cannot
  justify this forward replay on arbitrary mixed words.
* Each concrete `ra_conflict_replay` supplies the reverse simulation,
  using separation in the atomic profiles. Only conflict-clean prefixes
  need replay, even from WW-only UB. The stronger policy may fault earlier.
  `checked_iff_of_safe` gives agreement with SC when forward replay holds
  and SC cannot reach a conflict.

## Verification and limits

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Checks
```

The [examples](Checks.lean) distinguish monitor calculations from reachable
executions. They include the memory-only WW fault gap, a selected waiter's
private-step gate, successful and failed CAS, and the two-thread handoff.
These are finite safety results. They establish no fairness, progress,
Linux ABI refinement, SSA translation validation or glibc verification.

Neel Krishnaswami authored *SSA v2* and *The concurrent calculus*
(revision `80df7eaef18731316a51ccf036a32b6eb662b033`,
[source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)).
The extensions and race-policy transport here are Silmaril work.
