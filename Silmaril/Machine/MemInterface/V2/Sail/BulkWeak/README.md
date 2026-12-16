# Guarded Sail bulk loops under TSO and RA

An authorized call returns its destination. Which bytes must a weak
machine have at return, and who can see them? The
[endpoint theorems](Thms.lean) compare a protected part of the machine
with the successful reply and post-state of [Bulk](../Bulk/README.md).
The [RangeCSL rule](Range/Thms.lean) turns that comparison into a
frame-preserving resource update.

## What steps run

[Run](Defs.lean) uses the same `Bulk.Chain` and direction as the SC
loop. One iteration issues an ordinary Sail x86-64 byte read followed
by a write of the reply. A fill skips the read and uses the low eight
bits of its integer argument. A move with a higher destination visits
high addresses first. `Read` and `Write` include the typed request,
successful reply and observed bytes of the existing handler.

Choose a predicate `R` on absolute byte addresses. `Covers R c` requires
all bytes in both spans to belong to it. The source and destination may
overlap for a move. `Bulk.Allowed` on `Bulk.SC.checked` checks the mapping,
address width, object permissions, copy disjointness and isolation gate.
Even an empty operation must pass the original pointer checks.

Before a read, between reading and writing the saved byte, and after
the last write, `Gap` allows any finite number of independent environment
steps and peer requests. Peer reads and writes must miss **all** of
`R`. Peer fences are allowed. The TSO handler also permits flushes on
both sides of each request. This sufficient protection discipline
excludes even harmless peer reads of a shared source. It does not model
arbitrary scheduler steps, object retirement, device memory or RMWs.

## Which view to compare

`Returns R policy t c initial final` means that the original spec returns
`.ok c.dst` on `initial` and its post-state agrees with `final` everywhere
in `R`. The machine may change outside `R`.

| Theorem | Additional guard | Compared heaps |
| --- | --- | --- |
| `tso_returns` | `Clear` at entry | Issuer's FIFO overlay at both endpoints |
| `tso_drained` | `Clear` and empty issuer FIFO at both endpoints | Shared memory at both endpoints |
| `tso_fenced` | `Clear` and an actual issuer MFENCE after the loop | Entry overlay and shared memory after MFENCE |
| `ra_returns` | `Seen` at entry | Modification-order maxima at both endpoints |

* `Clear` excludes pending **peer** stores to protected addresses.
  Issuer flushes preserve forwarding, and disjoint peer flushes preserve
  the protected bytes. The guard holds again at return. MFENCE drains
  the issuer. Other FIFOs may still contain unrelated writes.
* `Seen` requires the issuer's view to be at least the latest stamp at
  every protected address. The [Sail RA model](../RA.md) forces a current
  read there and a later store. The proof preserves `Seen` through
  arbitrary eligible read sources, fresh store stamps and gaps.
  `ra_release` shows that an actual [mutex](../Mutex/README.md) unlock
  publishes these stamps. `ra_acquire` establishes `Seen` when the
  mutex still covers the latest stamps at lock time. A lock name alone
  supplies no such guarantee.

These theorems apply to **every completed run** satisfying their guards.
For existence, `realize` constructs executions for any successful
abstract call from initialized machines. `of_sc` embeds the SC loop with
empty FIFOs and `of_tso` transports a TSO loop starting empty and ending
with **all** FIFOs drained to RA, using the existing
[numbered FIFO simulation](../RA/Simulation/Thms.lean). That witness
preserves the full final heap. No fairness or termination theorem for
arbitrary initial histories or competing threads is required.

## Using the result in RangeCSL

The [resource interface](Range/Defs.lean) uses the
[RangeCSL algebra](../../../../../SSA/RangeCSL/README.md) based on
[Neel Krishnaswami's SSA development](../../../../../../NOTICES/KrishnaswamiSSA/README.md).

1. Use `Owns r c` for full destination permission and source read
   permission on one ambient resource. On an overlapping move the
   writer's share can supply the read permission. `own.covers` covers
   both spans with `domain r`.
2. Supply the relevant machine guard and a run protected on that domain.
   For RA, take `(ra_returns own.covers seen valid run).2`.
3. Feed that result to `Returns.patch project own join start`. Use
   `id` for partial bytes. The returned resource has the snapshot
   payloads on the destination, keeps its permissions, agrees with
   the concrete endpoint and still joins the same logical frame.

The frame is a resource-algebra frame. The postcondition makes no
agreement claim about unrelated machine bytes owned only by the frame.
Permissions alone do not establish isolation, valid lifetimes or current
views. The weak handlers carry ordinary bytes. The projection cannot
recover provenance or initialization metadata absent from those bytes.

## Limits illustrated by executions

[Litmus](Litmus/Thms.lean) gives two schedules for a two-byte fill on
both backends. A disjoint peer write survives outside the protected
range. With protection removed, a peer's single two-byte request
between the stores reads `[1,0]`. Neither endpoint has that value.
This is a handler-level counterexample to universal atomicity. Source
languages may instead classify such an unsynchronized access as UB.

[Tests](Tests.lean) also exhibit a reachable stale RA read, a forwarded
TSO byte missing from shared memory, an overlapping move, the rejected
overlapping copy and a composed resource rule. The correspondence
concerns successful calls. The [original guard contract](../Bulk/README.md#contract-and-outcomes)
retains blocked, unsupported and UB outcomes. No weak loop is certified
as a successful implementation of a rejected call.

Build the proofs, examples and transitive axiom audit from the repository root.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Tests
```
