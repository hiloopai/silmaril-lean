# SQLite clients on shared Sail memory

**Neel Krishnaswami**, *ssa-v2*, commit
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`lean/SSA/Run/Frame.lean`, `lean/SSA/Thread/Tok.lean`,
`lean/SSA/Iter/Sem.lean`, `lean/SSA/Model/Rel.lean`.
The [original port](../../../../NOTICES/KrishnaswamiSSA/README.md)
supplies the separation algebra and relational typed SSA interpretation.
The SQLite clients and theorems are new Silmaril developments.

Import [Mixed.Thms](Thms.lean) or [Clients.Thms](../Clients/Thms.lean).
Build both with `lake build --wfail +Silmaril.Machine.SQLiteCSL.Clients.Thms`.
These topics use the [mutex](../Mutex/README.md) and
[allocator](../Buffer/README.md) rules, the Sail
[ResourceMix](../../MemInterface/V2/Sail/ResourceMix/README.md)
handler and [RangeCSL](../../MemInterface/V2/Sail/RangeCSL/README.md).

## When the rules apply

The model uses the SQLite allocator profile, a non-NULL installed
locking mutex, no pinned bindings, and the guarded sequentially
consistent arena. The process bank owns the whole arena when idle.
A positive depth ticket proves the issuer owns the mutex. Inside the
arena use an independent fractional byte resource agreeing with
the actual optional bytes, including uninitialized bytes.

* `Live` checks the supplied generation, offset, permission, size and
  64-bit address bounds. `live_positive` derives the numeric bounds
  for positive checked spans in a valid table. Even empty spans need
  representable addresses and valid tickets when a call is issued.
* `memcpy_domain` derives disjointness from a whole destination and
  a separated positive source share. `memmove_domain` admits arbitrary
  overlap inside one owned interval. A source alias cannot be counted
  twice at full permission. A stale alias cannot regain authority by
  matching a new allocation's numeric address.
* `allowed` discharges the Sail guard. `execute` proves success of
  both the bulk specification and its directional byte loop at the
  same endpoint, with the very same range frame. `copy_triple` adds
  the process frame. `ssa_bulk` characterizes all normal results of
  the decoded LambdaSSA application with fixed tickets.
* `alloc_iff` relates all policy choices to the actual mixed
  allocator handler, including its failure replies. `alloc_step`,
  `free_step`, `lock_step` and `bulk_step` project completed calls
  to CSL steps, with explicit register, heap and mutex updates.

The loop is an isolated in-place computation. No environment step
occurs between its byte accesses. This result does not identify a
racy or weak-memory implementation with an atomic bulk call. At
the process level, competing clients can interleave at each exposed
step, subject to the same bank. Processing an unsupported, faulting
or blocked bulk reply as a successful client update is excluded.
There is no whole-C-program, scheduling fairness or liveness claim.

## Two clients

The SQLite authors' [public-domain printf.c](https://github.com/sqlite/sqlite/blob/version-3.50.4/src/printf.c)
in SQLite 3.50.4 has SHA-256
`d84281e90b1fa0815f4f2ebc6da60ccf0062cbe2614166a05fb32353492bce7a`.
`Clients.append_checked`, `append_output`, `append_triple` and
`append_points` cover the nonempty in-capacity memcpy branch of
[sqlite3_str_append](https://sqlite.org/c3ref/str_append.html).
The new length is the pure value `Append.len`. The model checks the
advanced destination and gives every resulting byte, including the
unchanged prefix and unused tail. It assumes live arena references
and an external protecting mutex. It excludes the C metadata stores,
static input strings, error handling, capacity growth and termination
of the final string.

`Clients.scratch_triple` and `guarded_scratch` verify an example
application of [sqlite3_realloc64](https://sqlite.org/c3ref/free.html).
It deliberately clears the entire requested span after success, skips
the fill on NULL, and retains the old pointer on positive-size failure.
`word` observes enter, successful resize, fill and leave on one mixed
Sail machine. `observed_run` converts that compiled λ_iter trace to
a finite CSL execution with identical allocator and mutex endpoints.
`observed_frame` restores the initial frame and bank at its exit.
`observed_example` witnesses all four events at a static mutex,
allocating eight bytes from an empty heap. The observed word has
no intervening external events. The general CSL safety triple also
allows other verified clients. The typed trace theorem concerns
this success path only.

## Proof cost

On Lean nightly-2026-11-05, ten elaborations of each symbolic append
client used the following heartbeats. The count includes the theorem
statement and excludes imported proofs.

| Source and destination | Proof | Heartbeats |
| --- | --- | ---: |
| Two slices | Apply `append_triple` | 133 |
| Two separating products of bytes | Rewrite with `points_eq` and apply `append_triple` | 176–177 |
| Two separating products of bytes | Apply `append_points` | 132 |

Use `Mathlib.Util.CountHeartbeats` and `#count_heartbeats! 10 in`
on anonymous examples with the signatures from the header. The
middle example uses the body of `append_points` in
[Examples](../../../Proofs/Machine/SQLiteCSL/Clients/Examples.lean).
Both reusable rules avoid expanding a length-dependent heap.
The one-heartbeat difference does not establish a speed advantage.
