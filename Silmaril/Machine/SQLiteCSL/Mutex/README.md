# SQLite mutex ownership

**Neel Krishnaswami**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/concurrent/model.md` §§5.7–5.8 and `lean/SSA/Thread/Tok.lean`,
motivated the treatment of framing and lock obligations. These are new
Silmaril proofs in the process separation institution. The logical
depth tickets are specific to this extension. See the
[status client](../../../SSA/SQLiteCSL/README.md),
[Sail contract](../../MemInterface/V2/Sail/SQLiteMutex/README.md)
and SQLite authors' [mutex API](https://sqlite.org/c3ref/mutex_alloc.html).

Build with `lake build --wfail +Silmaril.Machine.SQLiteCSL.Mutex.Thms`.

## Transfer and interference

`call` directly evaluates `SQLiteMutex.step`. The rules concern one
installed non-NULL key of a fixed kind in the locking backend, with
distinct natural-number thread identities. The bank requires this
slot to stay installed. Client code must respect that invariant.
UB and diagnostic errors are faults. A blocked enter cannot step.
These partial correctness triples imply no progress, fairness or
deadlock freedom. They do not cover freeing the mutex, allocation
failure, omitted symbols or stub backends. See [Try](../README.md#result-sensitive-try-lock)
for reply-sensitive try-lock rules.

Use `ticket l t 0` before entering. The bank reserves every logically
invalid ticket, so a compatible positive ticket uniquely determines
the owner and depth (`owner`). The reserved tail is a mathematical
function on slots, never enumerated or stored by SQLite. Choose
`l.base` above the data slots. `initial` constructs a compatible
resource for any bounded data and idle mutex. The proofs retain any
compatible frame, including other threads' tickets.

* `first` and `last` transfer the protected assertion once.
* `reenter`, `unwind` and `nested` require a dynamic recursive
  mutex. The inner region can keep the invariant open.
* `guarded`, `body_ticket`, `query` and `nested_query` compose
  these operations with a multi-step client. The nested query
  illustrates recursive use of the same body. It does not assert
  that SQLite installs a recursive mutex for its status counters.

## Sail and SSA boundary

`handler_step` projects every completed, non-NULL locking enter or
leave from `SQLiteMutex.extra` to the corresponding CSL process step.
It drops the event and the external memory/publication state.
`protocol_step` gives the SSA lock-control step, or stutter, for a
live issuer via `Dialect.protocol`. Extra publication guards may
restrict completion. The projection alone gives no memory visibility
or weak-memory adequacy claim. The client data in `query` are abstract
word slots. In a fork/join all participants must establish triples
over the same bank. Arbitrary unverified environment writes or
retirement of this key are outside that guarantee.
