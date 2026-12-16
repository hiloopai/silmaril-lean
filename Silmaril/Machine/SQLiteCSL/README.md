# Concurrent separation logic for SQLite clients

**Neel Krishnaswami** authored *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md),
[coverage ledger](../../../docs/projects/compilers/ssa-v2/concurrent.md)
and `notes/concurrent/model.md`, `lean/SSA/Conc/Model.lean`,
`lean/SSA/Thread/Obs.lean` at that revision.
The SQLite-specific models, tickets and proofs are new Silmaril work.
They preserve the pinned port. The SQLite authors' source references
and hashes are in the client guides.

The [word-field rules](../../SSA/SQLiteCSL/README.md) use the
process separation institution. The Machine topics connect that logic,
the original concurrent assertion calculus and the Sail handlers.
Build all SQLiteCSL headers with

```sh
lake build --wfail +Silmaril.Machine.SQLiteCSL.Concurrent.Thms +Silmaril.Machine.SQLiteCSL.Try.Thms
```

| Header under `Silmaril.Machine.SQLiteCSL` | Purpose |
| --- | --- |
| [Mutex.Thms](Mutex/README.md) | Installed mutex, owner, depth, enter/leave and status clients |
| [Try.Thms](Try/Thms.lean) | Try-lock status, recursion, NULL, handler projection |
| [Buffer.Thms](Buffer/README.md) | Arena ownership, staged realloc, concurrent free, institution |
| [Mixed.Thms](Mixed/README.md) | Checked spans and mixed Sail, isolated loop and LambdaSSA results |
| [Clients.Thms](Clients/Thms.lean) | String append, scratch initialization, typed λ_iter trace and frame |
| [Concurrent.Thms](Concurrent/Thms.lean) | Native assertions and byte loops under interference |

## Result-sensitive try-lock

`Try.outcome` derives the two cases from the Sail interpreter.
On inputs safe for enter, a locking attempt completes. It returns
SQLITE_BUSY without an edit or SQLITE_OK with exactly the edit that
enter would make. `of_enter` converts any such process triple to a
reply-sensitive triple. `first` transfers the protected assertion
only on success. `recursive` increments depth on success and keeps
the original depth on busy. These rules cover both settings of
try-lock support. `null_attempt` always returns OK without granting
ownership. `handler_step` retains the actual reply from the scheduled
handler. See the [SQLite mutex contract](https://sqlite.org/c3ref/mutex_alloc.html).
Programming errors such as reentering a nonrecursive mutex are
outside these preconditions.

## Which observations survive interference?

`Concurrent.native_and_process` proves the native bulk precondition,
exact machine result, native postcondition and process triple over
the same fractional byte resource. It uses the guarded SQLite policy
at a **fixed snapshot**. `append_assertion` derives the access
conditions from a fast-path client and two separating byte assertions
in Krishnaswami's `CAssn`. It relates the actual isolated loop to the
updated assertion, preserving the source share, an arbitrary assertion
frame, tokens and obligations.

For intervening writes, `mapped_allowed` checks an additional
restriction of the x86 Sail SC byte backend. Both spans must be
mapped. Optional uninitialized cells allowed by the allocator-level
copy need not meet that restriction. `interleaved` characterizes
**all** SC byte-loop endpoints as agreement with the isolated result
on every address in the caller's resource. The environment may
change bytes outside this resource before reads, between a load
and store and at the end. See
[the interleaving relation](../MemInterface/V2/Sail/RangeCSL/Interleaving/Defs.lean).
`append_interleaved` proves every inserted byte equals its original
source byte. It makes no claim for unowned bytes of the prefix or tail.

This SC comparison holds the mutex, allocation table, permissions and
lifetime fixed. The interference relation changes byte memory only.
The caller must justify those assumptions and protect each owned
address, including fractional reads. The theorem does not turn a
mutable lock policy into a permanent capability. It does not equate
racy accesses, concurrent retirement, TSO or release-acquire traces
with the isolated loop.
