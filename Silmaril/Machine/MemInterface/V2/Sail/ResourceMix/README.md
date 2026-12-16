# Allocation, mutexes and bulk memory in Sail

A successful bulk call can be observed as a Sail step, an execution of
Neel Krishnaswami’s typed SSA, or a concurrent separation logic (CSL)
process step on fractional byte shares. These observations share an
endpoint. Pointer provenance, lock ownership and fractional permission
are separate obligations.

Start with the [executable examples](Checks.lean). They include a typed
enter–allocate–fill schedule, a rejected allocation before acquisition,
a pinned mutex lifetime, same-address reuse, contention, overlapping
copies, incompatible writers and array allocation failures.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Checks
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Checks
```

## Models and projections

[Model](Defs.lean) adds two typed handlers to an existing
[Extension.Model](../Extension/README.md). Every arrow uses one state
map for all handlers and independent environment ticks. `keepLeft` and
`keepRight` retain the exact shared state. `realize` regroups a single
extension into a model. `joint` uses tags `((memory + left) + right)`.
Wrong command/event tag pairs have no step.

The [coherence laws](Thms.lean) cover swap, the faithful projections,
the square of memory reducts, deterministic restriction and monadic
performance. `left_image` characterizes finite runs of clients embedded
from the first vocabulary. `skip_handle` and the right institutional
corridor keep the original order of tags. Deleting mixed effects from
an arbitrary run can change later replies.

[The concrete models](Heap/Defs.lean) use checked single-byte
[allocation memory](../Alloc/README.md) and a sequentially consistent
(SC) heap. `generic k` uses [Mutex](../Mutex/README.md) and the generic
allocation policy. `sqlite k bindings` uses the SQLite allocation policy
and [SQLiteMutex](../SQLiteMutex/README.md). Initialize a live monitor
before expecting progress. The designated owner alone can access the
heap or allocator. `toAllocator` drops the lock frame on that fragment.
`toLocks` removes client restrictions. For raw x86 requests, `raw`
recovers `Alloc.protectedSC` and `Alloc.lockedSC` with explicit tickets.

By default, mutex handles are opaque. Optional ghost bindings reserve
whole allocations by base and generation. Activating a pin checks a
live writable byte. Leaving a mutex keeps its pin. Retiring the dynamic
mutex removes the pin without freeing the storage. The allocator checks
each proposed edit against active lookups, including same-address resize.
Unchanged-table failures remain possible. The [invariant](Heap/Thms.lean)
propagates validity, permanent retirement and backing across any finite
mixed word given an initially valid, backed state. Both concrete lock
handlers preserve the heap. Start with no active pins or provide their
backing explicitly. A monitor may be distinct from the pinned mutex.

## Bulk subsets and observations

For `X := protectedHeap p g locks`, set `h := bulkHandler m g`.
Every [Bulk.Mask](../Bulk/README.md) works, including the empty mask.

| Vocabulary above checked memory | Construction |
| --- | --- |
| Bulk alone | `Extension.Extended.mk X.base h` |
| Allocator and bulk | `keepRight.obj (stack X m h)` |
| Mutex and bulk | `keepRight.obj (stack (swap.obj X) m h)` |
| Both and bulk | `withBulk p g locks m` |

Restrictions keep the guards. A client without lock requests can start
in a state already granted access. The bulk wrapper pairs each resolved
call with the caller's actual tickets. Each checked span requires the
right address, live generation, permission, bounds and absence of a pin.
Even zero-length spans need valid tickets. A copy preserves unwritten
bytes. A fill initializes bytes. The bulk policy checks spans and overlap
before the isolation gate. Valid calls from a non-owner block.

[Outcome](Outcome/Defs.lean) distinguishes an unavailable transition,
a typed fault marker, and a faulting offer without a reply. Combine
classifiers in the order of the handlers, e.g.
`add (add heap (sqlite (.locking true))) (bulk m)`.
`defined` admits only clean prefixes. `first` tests an issued command
after such a prefix, without requiring control to consume a UB marker.
Only possible UB makes `allows` unconstrained. A diagnostic error,
a busy reply and a blocked enter are distinct.

[Finite trace sentences](Institution/Defs.lean) assert that every pair
of endpoints of one observed word is related by at least one of a list
of words. An empty list forbids the premise. Both reducts preserve and
reflect satisfaction and form a [commuting square](Institution/Thms.lean).
The [mask institution](Institution/Masks.lean) widens sentences and
restricts models. `Dialect.compile_iff` proves exact correspondence in
[λ_iter](Dialect/Thms.lean). Each issued command produces a packet of
its own reply type, event and next state. A partial test selects the
observed packet, then a fresh SSA binding passes the state forward.
Environment letters use the actual environment relation. This is a
translation of finite observations, including markers, with no claim
about generating arbitrary client control or preserving divergence.

## CSL and interference

[CSL.process](CSL/Defs.lean) uses the actual ticketed Sail handler and
Krishnaswami’s separation algebra through `Native.resource`. The
[range rules](../RangeCSL/README.md) require the whole destination share
and positive source shares. Overlapping move can use the same cells
twice. Copy still requires disjoint spans. No share and an owned cell
with an unwritten payload are distinct.

* [CSL.triple](CSL/Thms.lean) proves partial correctness with arbitrary
  compatible frames in `SeparationInstitution.Process`. Its bank fixes
  the allocation table and lock state. Byte values may vary.
* `realized` constructs a step, the directional loop result and the
  unchanged frame for an admitted call and an ambient resource agreeing
  with memory. `ssa_iff` identifies the same step in the joint typed
  dialect. `sc_replay` additionally requires mapped ordinary bytes for
  the isolated Sail load/store sequence.
* [Lifetime rules](CSL/Lifetime.lean) delimit changes of domain.
  `Supported` requires every owned address to lie inside live capacity.
  Fresh allocation supplies a whole share of its capacity. Release
  consumes that entire share, including padding, and preserves the
  supported frame. These are endpoint rules. Reestablish the bank
  after a table or ownership change.

The loop compares endpoints during exclusive access. The owner must
retain the monitor throughout, all competing clients must obey it, and
no environment action may alter the operands, permissions or lifetime
during the loop. The checked SC models have no independent environment
step. The results give no atomicity guarantee for interleaved byte
loops, TSO queues, RA histories, volatile memory, or unprotected aliases.

## Checked array lowering

[Calloc.lower](Calloc/Defs.lean) multiplies two unsigned 64-bit counts
exactly and reports overflow before narrowing. It uses `malloc64` and
only on a non-null reply runs a guarded zero fill of the requested
length. Zero size returns null. Allocation failure leaves the heap
unchanged. No intermediate pointer or heap is published.

[lower_eq](Calloc/Thms.lean) proves equality of the whole heap and
reply with `Alloc.calloc` for every choice when memset is enabled, the
issuer owns the monitor, and pins precede the next generation.
`past_of_backed` derives the last condition. Fresh writable permissions
and address bounds follow from installation. `success_path` constructs
both actual calls with no intervening tick. `CSL.calloc_frame` gives
ownership of the capacity at that endpoint. Padding remains unwritten.
The two events remain visible when observed individually.

## Public sources and scope

* [SQLite allocation contract](https://www.sqlite.org/c3ref/free.html)
  covers null free, nonpositive signed sizes, positive resize failure,
  actual capacity and lifetime. Alignment is at least eight bytes, or
  four under `SQLITE_4_BYTE_ALIGNED_MALLOC`.
* [SQLite mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
  distinguishes dynamic and internal static mutexes, recursion, blocking,
  try/busy and null calls. The examples using a static monitor model
  internal code. The protected instance uses locking mode. A NOOP or
  omitted backend cannot supply its ownership guarantee.
* [SQLite 3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip),
  `sqlite3.c` SHA-256
  `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
  See the [mutex wrappers](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L30660),
  [size limit and memory statistics guard](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L32122)
  and [internal one-size zero allocator](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L32406).
  The global client monitor, pins and checked two-factor array API
  are modeling choices. SQLite exposes no public two-factor calloc here.
* **Neel Krishnaswami** authored the typed calculus, relational model and
  separation algebra in [*ssa-v2*](../../../../../../docs/projects/compilers/ssa-v2/README.md),
  revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
  See the [source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md).
  The mixed handlers, translations and proofs here are Silmaril extensions.
