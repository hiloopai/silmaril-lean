# Sail memory models with write/write and read/write race UB

**Neel Krishnaswami** authored *SSA v2* and *The concurrent calculus*
(revision `80df7eaef18731316a51ccf036a32b6eb662b033`, [source notice](../../../../../NOTICES/KrishnaswamiSSA/README.md)).
The Sail race-policy comparisons, proofs and litmus programs here are new
Silmaril work. They make no correction to the source calculus.

For any one Sail V2 control graph and initial state, each arrow preserves
every finite observation. WW means write/write. RW includes both orders
of read/write. UB means undefined behavior.

```text
 SC + WW UB  ⊆    TSO + WW UB  ⊆    RA + WW UB  ⊆    RW + WW UB
 ↑                 ↑                 ↑
 SC          ⊆    TSO          ⊆    RA
```

The upper line leaves RW accesses to the indicated memory model until the
first WW race. Under full conflict UB, the choice of SC, TSO or RA makes
no difference. If SC cannot reach a full conflict, all seven semantics
agree. Each arrow can be strict on completed outcomes for some program.

## Using the ladder

Import [`RaceLadder.Thms`](RaceLadder/Thms.lean). The namespace is
`Silmaril.Machine.MemInterface.V2.Sail.RaceLadder`.
[The definitions](RaceLadder/Defs.lean) take a
[`Control.Program x86Interface T Q`](Control/Defs.lean) with decidable
thread equality. For fixed control `q` and partial byte memory `m`,
`Runs b P q q' m es u` observes the global instruction word `es`, residual
control `q'` and final partial memory `u`. Instructions retain the issuing
thread, address, data including load replies, and MFENCE. Private ticks,
store propagation and RA timestamps are hidden.

* `Runs .sc` and `Runs .tso` use [the visible handlers](Visible/Thms.lean).
  TSO buffers start and end empty. [`RA.Runs`](RA.md) starts at stamp zero
  and returns the bytewise latest memory. An undrained shared heap can
  differ, as [`RA.Litmus.undrained_counterexample`](RA/Litmus/Thms.lean) shows.
* `Checked b .writesOnly` and `Checked b .conflict` use the
  [existing race detector](RaceUB.md). A defined run checks the same
  word as the handler. `checked_sc_iff`, `checked_tso_iff` and
  `checked_ra_iff` give exact characterizations.
* `outcomes m done project (Checked b .writesOnly P q)` builds a
  [`BehSet`](../../../BehSet/Defs.lean). For all finite prefixes take
  `done := fun _ => True`. To require completion, test the endpoint
  (for instance WHILE skip). The empty word is eligible. A common
  projection can hide the word or heap. `ladder` proves the displayed
  inclusions simultaneously for any such filter and projection.

| Result | Declarations |
| --- | --- |
| Original handlers | `sc_to_tso`, `tso_to_ra` |
| Add a race policy | `base_to_checked`, `checked_iff_of_no_fault` |
| Preserve a fixed policy | `checked_sc_to_tso`, `checked_tso_to_ra` |
| Reach the full policy | `fault_to_conflict`, `checked_to_conflict` |
| Full policy independent of the underlying machine | `fault_conflict_iff`, `checked_conflict_iff` |
| Agreement with SC on programs without SC-reachable conflicts | `base_iff_sc_of_no_conflict`, `checked_iff_sc_of_no_conflict` |

## What triggers UB

An ordinary access covers a half-open interval of bytes. One overlapping
byte suffices, even at unequal widths or unaligned addresses. Empty spans
and read/read pairs never race. Base addresses are 64-bit, offsets are
natural numbers without wraparound. SC steps and TSO flushes write a whole
span, and TSO forwards buffered bytes. RA assigns one release stamp per
store and can acquire different sources per byte subject to its view bounds.

The [HB path](RaceUB/Thms.lean) relates distinct occurrences in trace order.
For plain words it reduces to same-thread order. Neither the RA visibility
bounds imposed by reads and fences nor mere global issue order supplies
cross-thread race synchronization. A pair of *unordered* overlapping
ordinary accesses therefore triggers WW UB if both write and full UB if
either writes. RMWs, atomic halves, instruction fetches, tagged accesses,
weak fences and exception replies lie outside the successful handler
language. No mixed atomic/ordinary claim is made.

`Fault` requires a control path to the first racing **offer** and a
machine execution validating every prior reply on that path. The prefix
must be clean for the chosen policy. A tentative successful reply
witnesses admission of the last request by control. Detection precedes
the actual reply and any hole check on this last request. Error-only offers
are excluded. Pending TSO writes are allowed at the fault.

One reachable fault admits every typed observation from the start.
The fault path can diverge from the queried word and need never complete.
Completion and projection apply to the admitted observations, never to
the fault witness. This whole-program convention makes no fairness,
termination or infinite-trace claim.

## Why the last arrow holds

The [proofs](../../../../Proofs/Machine/MemInterface/V2/Sail/RaceLadder/Inclusion.lean)
separate two obligations. Defined runs use `Visible.of_sc`, `RA.of_tso`
and [`RaceUB.of_ra`](RaceUB/RA/Thms.lean). For a fault, `fault_sc_to_tso`
embeds the clean prefix. `fault_tso_to_ra` uses `RA.of_tso_prefix` to
replay the word even with pending stores. No heap equality is needed at
the offer.

For RA to full UB, `fault_replay` cuts the prefix at the first full
conflict. If it is clean throughout, `RaceUB.ra_replay` reaches the WW
offer on SC and the full detector accepts the same pair. Otherwise
`RaceUB.clean_or_fault` reaches an earlier full conflict on SC. It never
needs to reproduce a stale RA reply at that conflict. In
[`ww_fault_gap`](../../../../Proofs/Machine/MemInterface/V2/Sail/RaceLadder/Gate.lean),
a stale read enables a second writer. TSO reaches WW with a pending
store, SC cannot reach WW, and SC can reach the earlier RW offer.

For the separate [protocol](RaceUB/Protocol/Defs.lean), successful mutex
release/acquire, spawn and join transmit HB and RA views. The scheduler
checks ownership and thread lifetimes. `protocol_checked_ra_to_conflict`
proves the last arrow for that larger word and the protocol endpoints.
The three-handler diagram above uses plain instructions throughout.

## Strictness and connections

* [Store buffering](RaceLadder/StoreBuffering/Thms.lean) reuses the shared
  WHILE program and observes only the two load replies at skip.
  `ww_sc`, `ww_tso` and `ww_ra` recover the existing outcomes exactly.
  Two zeros witness `ww_sc_lt_ww_tso` and `tso_not_subset_ww_sc`.
* [IRIW](RaceLadder/IRIW/Thms.lean) has two writers to distinct bytes and
  two readers visiting them in opposite orders. `ra_allowed` gives a
  concrete word. `tso_forbidden` excludes both readers returning `(1,0)`
  on **every** schedule, even before drainage. Thus `tso_lt_ra` and
  `ww_tso_lt_ww_ra` remain strict after hiding the entire word and heap.
  `ra_not_subset_ww_tso` also rules out the diagonal inclusion.
* On the same IRIW layout, `ww_ra_lt_conflict` uses a returned byte of
  two. Initial and stored bytes are binary, so only full UB admits that
  result. Aliasing the two write addresses gives `base_lt_ww` for each
  model and `ww_not_subset_ra`. Equal values do not prevent a race.
* [The SSA check](RaceLadder/Tests.lean) applies the ladder to
  [the lowered blocks](BlockBridge/README.md), preserving the yields,
  word and heap. [The source correspondence](../../../../Courses/ConcurrentSSA/Sail/README.md)
  relates their replay to Krishnaswami's typed terms.
  [The x86 candidate bridge](AxiomaticBridge/README.md) uses per-thread
  words and has extra footprint conditions. Its candidate-level RA and
  catch-fire relations are distinct from these operational semantics.

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Tests
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Tests
```
