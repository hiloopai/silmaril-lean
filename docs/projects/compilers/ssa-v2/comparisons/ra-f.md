# RA-F · Non-atomic history compression

**[Neel Krishnaswami][notice]** posed RA-F in *ssa-v2*,
`notes/concurrent/ra/proofs.md` (RA-F), with the machines in
`model.md` R1–R4, at [revision `b38772309c535fd1b8fd0c80639f50b3617641aa`][b387].
The original pin is `80df7eaef18731316a51ccf036a32b6eb662b033`.
Krishnaswami’s later [`RAV.mach`][mach] supplies the compact side.
The [reference fragment][defs], correspondence and examples are new Silmaril work.

**Result.** The two sides admit the same finite schedules of ordinary heap
actions and view-copying forks, including the possibility of a first fault,
under globally fresh allocation and hidden initialization. The full program
conjecture remains open.

## What RA-F asks

The sketch compares runs with the non-atomic part of the machine in
[Kaiser et al.][paper]. A program should never read a cell between
allocation and its first write. At each live address, keep messages at or
above the last non-atomic timestamp `N`. Discard the history on deletion.
An SSA fault should correspond to a race or invalid access. The sketch
leaves the state relation, reuse of forgotten names and the meaning of
program-level race reachability unsettled.

## What the theorem observes

`Trace` saves a finite table of thread views. A label records the acting
thread, operation, address and data, or both fork IDs. `CompactStep` checks
membership in the actual SSA result set, using the displayed allocation
name as representative. `FullStep` uses complete histories, SSA values and
the non-atomic rules below. Clocks and marker writes are hidden.
`FreshTrace` reserves every allocated address and every name in a stored
value, even after overwrite or free. An allocation also avoids names in its
initializer. From empty memory and one zero view, freshness is the only
hypothesis of the trace equivalence.

| Claim | Checked evidence in [`SSA.RAF`][api] |
|---|---|
| The old messages cannot affect a successful access. | `reads_iff` forces both the observed and selected times to equal `N`. `writes_iff` reduces freshness to a bound by `N`. `raceII_iff` equates the two race tests when `N` is the maximum. |
| The proposed suffix describes the compact heap. | `live_suffix` gives the singleton, value and related publication after clock translation. `absent_iff` gives virgin or deleted. `from_empty` independently proves a unique initial allocation marker, terminal deletion, and justified publications and thread views. |
| Successful runs match. | `expand_trace` and `compress_trace` preserve every label and relate endpoints. `Related` requires singleton live histories and a sufficient name reserve. `Tables` requires matching IDs and justified reference views. `Extends` retains every earlier message and tombstone. |
| Faults match. | `read_fault_iff`, `write_fault_iff`, `free_fault_iff` characterize rejection, quantifying over all read results. `fault_iff` compares with SSA’s `none`. `reachesFault_iff` compares existence after the same successful prefix. `stale_after_fork` exhibits a race on both sides. |

## Two limits that affect the proof

* **Clocks.** Zero represents an absent view coordinate. Positive clocks
  encode message times. In this convention `alloc_one` exhibits a compact
  allocation at 1, while the reference needs two positive times.
  `stamp` sends positive `t` to `t + 1` and fixes zero. Compression accepts
  every earlier positive marker time. By `free_advances`, deletion advances
  the reference clock. SSA free leaves the view unchanged. `Views` stops
  comparing that coordinate permanently, including in saved publications.
* **Initialization.** `collapse_initialization` moves the initializing write
  before an interval in which other threads act on other addresses and no
  fork uses the allocator’s slot. The final archive and thread table are
  unchanged. Without isolation, `fork_before_init` gives a child that
  inherits the marker clock and faults on a read **after** initialization.
  `alloc_then_fork_safe` excludes that fault after compact allocation and
  fork. This distinguishes schedules with no early read. It does not
  refute a program translation that keeps the pair private.

## Reference and scope

Jan-Oliver Kaiser, Hoang-Hai Dang, Derek Dreyer, Ori Lahav and Viktor
Vafeiadis, [*Strong Logic for Weak Memory*, ECOOP 2017][paper], Fig. 2
(Read, Write-na, Race-I/II, Fork) and p. 17:25 (allocation and deletion).
Compare the public [Rocq definitions][rocq] `thread_red`, `drf_red`,
`alloc_red`, `view_ok` and `machine_red`. In that development `drf_red`
is a **premise of successful reduction**. Here invalid, uninitialized and
racy accesses yield one fault observation at action boundaries.
`Justified` rules out clocks ahead of the log. The lifetime invariant
makes the latest payload sufficient to test whether a cell is live.

This is an independent Lean specialization of the published memory rules.
There is no imported Rocq semantics, proof about Iris assertions, translation
of program syntax, or equivalence of arbitrary SSA pools and λRN. Atomics,
RMWs, locks, join, name reuse up to renaming, infinite schedules and a
program-wide DRF criterion lie outside these theorems. The [earlier RA
model][ra] admits atomic histories and has different access rules.

## Public client

```lean
import Silmaril.SSA.RAHistoryCompression.Thms

open SSA SSA.RAF

example {es : List (Label ℕ ℕ)} {D : Finset ℕ} (h : FreshTrace ∅ es D) :
    (∃ n S, Trace CompactStep .empty (FMap.single 0 .zero) es n S) ↔
    (∃ K T, Trace FullStep (fun _ => .empty) (FMap.single 0 .zero) es K T) :=
  trace_iff initial (initial_tables 0) h
```

Build this example and the [fork and use-after-free clients][tests] with
`lake --wfail build +Silmaril.SSA.RAHistoryCompression.Tests`.
Use `#print axioms SSA.RAF.reachesFault_iff` to inspect a theorem’s dependencies.

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[b387]: ../../../ssa-krishnaswami-b387.md
[mach]: ../../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Act/Defs.lean
[defs]: ../../../../../Silmaril/SSA/RAHistoryCompression/Defs.lean
[api]: ../../../../../Silmaril/SSA/RAHistoryCompression/Thms.lean
[tests]: ../../../../../Silmaril/SSA/RAHistoryCompression/Tests.lean
[ra]: ra.md
[paper]: https://doi.org/10.4230/LIPIcs.ECOOP.2017.17
[rocq]: https://gitlab.mpi-sws.org/FP/sra-gps/-/blob/ec30ad9f35a6eab4dd13ced43b8c4d5ac343685d/theories/lang/machine.v
