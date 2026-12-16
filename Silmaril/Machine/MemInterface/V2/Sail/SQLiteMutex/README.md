# SQLite mutexes over Sail memory

The public namespace is `Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex`.
The extension is independent of heap allocation. Its `api : Interface` has
`Op.alloc (id : Int)`, `enter`, `attempt` (try), `leave` and `free`.
A `Handle := Option Nat` names an opaque lifetime, with `none` for NULL.
Replies are respectively a handle, unit, a status, unit and unit.

For composition, `step` computes an outcome on `State T` alone. Successful
events carry an optional `Mutex.Op` for the first acquire or final release.
The `extra` handler composes these edges with `Mutex.Visibility`. Use
`Extension.sum I api` with a chosen base interface, or frame the state in
a larger product. The default representation assigns no heap bytes to a
mutex. A guarded alternative can reserve spans. No allocator internals,
byte layouts or callback addresses are required.

## Locking contract

[Defs](Defs.lean) distinguishes a completed call, a blocked offer, UB
and a diagnostic error. Only `.done reply edit` advances the caller.
`edit.apply` computes the new slots. BUSY and NULL are *replies*.

| Call | Behavior in `.locking true` |
| --- | --- |
| `alloc 0` / `alloc 1` | Fresh FAST / RECURSIVE, initially idle. Failure returns NULL. |
| `alloc 2` through `alloc 13` | Same preexisting mutex for each ID, even while held. Initialization can fail. |
| `enter` / `attempt` | Acquire an idle mutex. If another thread owns it, enter blocks and try returns BUSY (5). Successful try gives OK (0). |
| Reentry | RECURSIVE increments depth. FAST and static self-entry are UB, even if a particular backend implements recursive FAST. |
| `leave` | The owner decrements depth. Only the last leave releases. Leaving without ownership is UB. |
| `free` | Retire an idle dynamic lifetime. Freeing a static mutex is UB. |
| NULL | All four handle operations have no effect. Try returns OK. |

SQLite reserves the static IDs for internal use. In order they are MAIN,
MEM, OPEN, PRNG, LRU, PMEM, APP1–3 and VFS1–3. The public page says
“nine” but lists twelve. The pinned header assigns twelve distinct numbers
(lines 8956–8974), including aliases MASTER, MEM2 and LRU2.

The following choices bound the model.

* Invalid IDs are outside the contract and yield `.error .invalidId`.
  Stale/double-freed handles and destruction while held are safety faults
  classified as UB here. The pthread backend asserts zero references on
  free. No platform return code is inferred from that assertion.
* `available` abstracts initialization and allocation success. The handler
  admits both choices on each allocation. It does not track global
  initialization, shutdown or exhaustion. An application can narrow the
  choice by using `step` directly.
* Ghost keys never recycle. Static keys are ID minus two. Dynamic keys
  begin at 12. This distinguishes lifetimes even if a native allocator
  reuses addresses. `sqlite3_free` requires an unreleased heap allocation
  or NULL. It cannot substitute for `sqlite3_mutex_free`.
* Calls linearize at completion. A blocked enter stays at its request in
  the SSA program. Custom control must keep the caller there. Destruction
  also requires client quiescence with respect to concurrent native calls.
  The model has no wait queue, in-flight references, fairness or progress
  guarantee. Every issuer in the Sail ownership protocol is active.

## Build options

See the pinned amalgamation, lines 18589–18633, 30603–30723,
30786–30971 and 31134–31369. The mode stays fixed during a run.

* `.locking true` models the public locking methods. With default core
  mutexes, both Unix THREADSAFE=1 and THREADSAFE=2 use pthreads. Their
  connection serialization defaults differ. The private `sqlite3MutexAlloc`
  gate on `bCoreMutex` is distinct from the public wrapper.
* `.locking false` gives BUSY on valid non-NULL tries, even if idle.
  This documented fallback is unsuitable for Unix ENABLE_SETLK_TIMEOUT.
* `.noop` models initialized, non-debug NOOP methods. Allocation gives
  one sentinel (native value 8). Calls transmit no edges and perform no
  exclusion or misuse checks. Use only in a single-threaded setting.
* `.omitted` diagnoses calls to absent public symbols. Under THREADSAFE=0
  the amalgamation instead uses internal macros. `stub` gives their
  results on already evaluated operands. It does not model C macro
  argument evaluation. DEBUG, API_ARMOR and custom callbacks can differ.

## Composition and observations

[Models](Models.lean) reuses the category of Sail extensions. The base
state, slots and published views form a product. `forget` restricts the
vocabulary on objects and simulations while retaining that product.
`forgetStep` and `forgetImpl` use the deterministic and monadic
categories. `memory_only` is the satisfaction equivalence for finite
observations of the original vocabulary at any fixed resource state.
There is no new institution or assertion language.

[Theorems](Thms.lean) give the following guarantees.

* `valid_run` preserves permanent static keys, freshness of the cursor
  and the recursive depth invariant. `persists` excludes reuse.
* `projection` maps **defined finite runs** to the existing Sail mutex
  machine. First acquire and last release retain their issuer and key.
  Other completions become private ticks. Target control guesses a possible
  local completion and loses lifetime and depth checks. This is one-way.
* `exclusion`, `actions` and `protected_no_race` reuse the ownership
  protocol and race monitor. Protection must cover every overlapping
  byte. `ra_publication` gives sequential observations for a protected
  byte with initially zero views.
* The three frame lemmas preserve ordinary memory. TSO requires the
  issuer's FIFO empty on both edges. Propagation remains independent.
  `scToTso` embeds SC with empty FIFOs. RA joins publication views on
  edges, which can change future reads.

**Experimental byte reservation.** Pass `overlaps reserved` to `guarded`
to forbid reads and writes intersecting a chosen set of bytes. This
checks the whole nonwrapping request span at issue. It reserves no
particular C layout. Zero-length spans and barriers do not overlap.
If reservations change, the client must account for outstanding stores
and allocator conflicts. `dropGuard` maps defined steps to the ghost
model. Full may-UB behaviors need not obey that inclusion.

`checked` takes a race policy and a forbidden-request predicate (use
`fun _ _ => False` for ghost memory). A feasible race-clean prefix and
an offered misuse or first racing access admit *every* endpoint and
word. Otherwise the entire word must be feasible and clean. Diagnostic
errors and blocked requests alone do not trigger this rule. Clients
supply start, completion and final-memory predicates.

## Typed SSA

[Dialect](Dialect/Defs.lean) uses Neel Krishnaswami's intrinsically typed
`SSA.Tm` via [SimpleProfiles](../../../../../SSA/SimpleProfiles/Syntax.lean).
It adds five effectful prototypes, byte load/store and MFENCE. IDs are
signed i32, try returns i32, and handles are pointer-typed. The
`adapter` is a partial interface morphism. Memory aborts and allocation
replies that fail the pointer round-trip check have no returning SSA step.
`Layout` parameterizes pointer placement. `sequential` encodes key
`k` as `k+1` when representable. The native NOOP pointer needs a different
encoding. Clients must supply pointer provenance
and a suitable layout for the chosen backend.

[Correspondence](Dialect/Thms.lean) proves `body_iff` for acyclic bodies
with one issuer, ordered events, exact replies and independent environment
steps. `protocol` separately simulates creation, retirement and outer
transfers in `MemoryDialects.Control` with a live issuer and installed
static locks. Neither theorem claims equivalence of full concurrent SSA,
SQLite machine code or a specific OS mutex implementation.

## Reproduce

[Tests](Tests.lean) executes a recursive two-thread handoff and witnesses
a typed allocate/enter/store/leave/free program. It also checks failed
allocation, misuse, NULL, disabled try, build modes, pending TSO stores,
overlapping reservations, memory aborts and pointer overflow.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Tests
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Tests
```

## References

* [SQLite mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
* [SQLite heap allocation contract](https://www.sqlite.org/c3ref/free.html)
* [SQLite 3.54.1 source](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
  SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
* [Sail mutex model](../Mutex/README.md) and [interface extensions](../Extension/README.md)
* Neel Krishnaswami, [*ssa-v2*](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
  revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
