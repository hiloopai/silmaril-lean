# Allocation over Sail byte memory

The namespace is `Silmaril.Machine.MemInterface.V2.Sail.Alloc`.

## Composition points

* `Ptr = Option Ref` carries a base, generation, offset and permissions.
  `none` is NULL. `Ref.address` is a byte address. Numeric address equality
  does not establish lifetime identity.
* `Heap` pairs the existing partial byte `Mem` with a `Table` of live
  blocks and a fresh generation counter. `Heap.check` checks a reference,
  access mode and span. Other byte operations can reuse it.
* `api` contains the six allocation requests. `memory` checks byte
  loads and stores. `callocAPI` adds a separate checked array allocation.
  These are independent typed Sail interfaces. Use `Extension.sum` to
  add requests, and `Extension.forget` to restrict a model while
  retaining its state. Guards can consult the joint state and issuer.

The public [allocation contract](https://www.sqlite.org/c3ref/free.html)
and [mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
describe separate resource families. Neither a lock key nor a mutex
handle is an allocation reference. The typed SSA foundation is by
[Neel Krishnaswami](../../../../../../NOTICES/KrishnaswamiSSA/README.md).

## Running a client

[Defs](Defs.lean) is executable. `run policy heap choice op` returns a
typed reply and the next heap. `Choice.layout` proposes an address and a
usable capacity. Base zero (the default), a policy rejection or lack of
room yields NULL on a positive allocation request. This represents
allocation failure without prescribing a search algorithm. The relational
model quantifies over all choices. `handler_iff` proves that normalizing
arbitrary proposals and quantifying over admissible ones give the same
steps.

[Checks](Checks.lean) includes a typed SSA client that tests malloc for
NULL, writes a byte, reads it through a borrowed alias, frees the block
and returns the saved value. Try these commands in a scratch Lean file.

```lean
import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks
open Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks
#eval demo plan   -- returns 42, no live blocks, next generation 1
#eval demo {}     -- NULL branch, no allocation, next generation 0
#eval staleDemo   -- first invalid load after free
```

## Lifetime and contents

The initial table is empty. A valid live block has positive base and
request, capacity at least the request, and exclusive end at most
`2^64`. Capacities are therefore representable by unsigned 64-bit
results. The whole capacity is usable. Live spans are pairwise disjoint,
with distinct generations below `next`. Offset and span arithmetic use
natural numbers without wraparound.

Every successful allocation, including in-place realloc, consumes a new
generation. Aliases share the bytes and lifetime of their block.
`advance` retains permissions. `borrow` removes write and release
authority. Inspect requires read permission and release requires release
permission. Both require offset zero. These are ghost permissions for
clients. External users must supply authentic references from this heap
and avoid forging capabilities or resetting the counter.

| Call | Effect |
| --- | --- |
| `malloc`, `malloc64` | Signed 32-bit nonpositive requests and unsigned 64-bit zero return NULL. Positive success installs a fresh block. |
| `realloc`, `realloc64` | NULL behaves as malloc of the same width. For a live base, nonpositive size releases and returns NULL. Positive failure leaves the entire heap unchanged. |
| `free` | NULL is a no-op. A valid release removes the lifetime and clears the span. |
| `msize` | NULL gives zero. A live base gives a 64-bit size. An interior or stale pointer is invalid. |
| `callocAPI` | Experimental count and element size, both unsigned 64-bit. A product ≥ `2^64` yields a defined overflow error. Zero returns NULL. Success zeroes the requested bytes. |

Successful realloc copies `min(new request, old capacity)` bytes,
including their initialization status, from the pre-call snapshot.
The rest of the new capacity starts unwritten. A move can overlap the
retired block but cannot overlap any surviving block. Clearing bytes
models loss of access and knowledge. It implies no physical scrubbing.

[Thms](Thms.lean) proves `run_safe`, `calloc_safe`, `checked_live`,
`replace_check`, `allocation_profile`, `resize_failure`, `resize_bytes`
and `calloc_zeroed`. `freed_dead` and `resized_dead` establish permanent
retirement. `Table.SafeAfter` composes across calls and preserves both
validity and every dead generation. `dead_check` applies to *all* aliases
of that generation, including after reuse. `double_free` and
`stale_load` expose the first fault.

## SQLite and experimental policies

The [SQLite API](https://www.sqlite.org/c3ref/free.html) promises the
size of the allocation. The following sets describe possible reports
for request `N` and capacity `M`. `measure_bounds` and `sqlite_size`
include conversion to the machine word.

| Size rule | Reports | Status |
| --- | --- | --- |
| `.exact` | `M` | SQLite |
| `.guaranteed` | `N ≤ report ≤ M` | Experimental conservative usable size |
| `.weak` | `0 ≤ report ≤ M` | Experimental, can understate even the request |

`Policy.generic` uses byte alignment and weak reports. `Policy.sqlite`
requires eight-byte alignment and exact reports. `Policy.aligned4`
models the `SQLITE_4_BYTE_ALIGNED_MALLOC` build option. `Policy.pinned`
additionally limits requests to 2147483391 with default alignment.
[Policy simulations](Models/Thms.lean) preserve the issuer, reply, event
and state. `pinnedToSQLite`, `eightToFour` and `sqliteToGeneric` follow
from divisibility of alignments, inclusion of request ranges and the
ordering of size rules. The memory policy stays fixed.

The [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
is pinned here as [sqlite3.c](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
See lines 14830–14834 for the configurable ceiling, 16268–16278 for
alignment, 32124–32235 for malloc, xSize and free, and 32330–32410 for
realloc and the internal zeroing helper. Equal rounded sizes can return
the same address. The model abstracts initialization, accounting,
allocator callbacks and implementation-specific retained bytes. It
assumes an initialized subsystem. The internal helper does not add a
public SQLite calloc. This is a contract model without a C refinement proof.

## Scheduling and restriction

[Models](Models/Defs.lean) supplies `handler` and `attach` for an
arbitrary shared state. Supply heap accessors that round-trip changes
and preserve the other resources. The guard `ready issuer op state`
can consult `op.target` for possible retirement. A closed guard disables
the tick. It produces neither NULL nor an error. Environment steps,
fairness and resource quiescence belong to the chosen backend.

* `heapModel` serializes checked byte and allocator steps. `arrayModel`
  adds calloc. These ungated models supply no data-race detector.
* `lockedSC` uses the existing [Sail SC mutex](../Mutex/README.md).
  The issuer must own a designated lock for every allocator call and
  raw load or store. The client supplies a trusted provenance ticket
  for each issuer and raw instruction. Its address must match and the
  whole span must pass `Heap.check`. This static ticket function suits
  clients with fixed provenance per instruction. The SC backend still
  requires mapped bytes for loads. Invalid raw offers have no transition.
  Checked byte requests instead report invalid access explicitly.
* `locked_preserves` proves ownership, lock framing and metadata
  preservation. `projectSC` simulates restricted memory and mutex
  steps in `Mutex.sc`. Allocation steps can change the heap. The
  projection makes no claim about erasing such steps from mixed runs.
  Buffered stores and historical reads require additional reuse guards
  for TSO and RA. No such allocator backend is supplied.

This client lock is separate from SQLite's internal accounting lock.
The [mutex API](https://www.sqlite.org/c3ref/mutex_alloc.html) distinguishes
dynamic and static handles. The pinned wrappers dispatch through the
configured mutex methods (lines 30660 onward). Neither static lock
identity nor a successful allocation grants client ownership.

`forget` and `forgetCalloc` use the existing
[extension category](../Extension/README.md) and keep the whole state.
[Institution](Institution/Defs.lean) builds a functor on three ordered
signatures, from base through allocation to calloc. Sentences are finite
words of environment ticks and issuer/request/reply/event records.
Satisfaction means feasibility between some endpoints. `path_embed`
proves equality at fixed endpoints, including environment steps.
`reduct_combined` relates restriction of a tagged model to the existing
forgetful functor. This institution expresses feasibility of diagnostic
traces before any UB closure.

## Typed correspondence and faults

[Dialect](Dialect/Defs.lean) instantiates Neel Krishnaswami's
`SSA.Sig`, `SSA.Tm` and `SSA.Reg` from *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The allocator signature,
interpreter and proofs here are new. Sizes have separate signed and
unsigned sorts. Pointers retain provenance. `lower` supports stoup
returns, bindings and case analysis. Other label computations yield
`.unsupported`. The interpreter stops on the first fault.

[Correspondence proofs](Dialect/Thms.lean) give a two-sided interface
isomorphism `callIso`, whole-tree deterministic equality `execute_eq`
and scheduler equality `scheduled` under reply adaptation. `outcomes_iff`
equates independent per-step choices with single-threaded handler
executions. `outcomes_safe` preserves metadata even at a diagnostic exit.

Inside a live span, a missing byte denotes unwritten storage. SQLite
does not promise initial values. The default `.unspecified` policy
allows a fresh arbitrary value on each read. The experimental `.ub`
policy diagnoses the read. `admits` gives sequential may-UB semantics.
Any reachable UB admits every final observation. Overflow remains a
defined error and unsupported control has no defined observation.
`unspecified_read` and `undefined_read` prove the difference on one
unwritten byte, including the final heap. The closure is separate from
scheduler blocking and from concurrent race analysis.

## Verification

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks
```
