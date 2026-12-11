# Full rollback and tracked restart after a mixed FK refusal

Use [Restart.Thms](Thms.lean) in the namespace
`Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart`.
[Definitions](Defs.lean) · [Exact image profile](../README.md)

## Recovery boundary

The integer engine stops on a rejected statement. There is **no
post-error connection** in its result. In particular, applying COMMIT
to the engine's input cannot predict SQLite's next COMMIT. A successful
statement followed by a refused commit is a different case. The engine
already supplies the statement's successor.

For full transaction rollback, independently establish that enforcement
is enabled and the still-open transaction has the admitted image as
its origin. The current rows, counters and savepoint stack can be
arbitrary. The following results use the existing connection operations.

| Theorem | Guarantee |
| --- | --- |
| `rollback_exact` | Full modeled rollback restores all three original populations, leaves enforcement enabled, clears the override and all counters, and closes the transaction. |
| `begin_iff`, `counters_refused`, `swap_begin` | The client guard accepts precisely a `Savepoint.Closed` connection. It checks all counters individually and recounts both edges. Clause order has no effect on admission. |
| `rollback_begin_iff`, `dirty_refused` | After rollback the guard starts a fresh explicit transaction exactly when the origin satisfies both FKs. It refuses a restored orphan. |
| `retained_restart`, `fresh_live`, `restarted_commit` | Given a live prefix and independent evidence of origin retention, rollback and checked BEGIN recover a live transaction with no nested savepoints. A successful restarted write sequence and accepted commit preserve FK validity. |
| `reports_iff`, `pending_untracked` | Empty diagnostics on both edges characterize row validity. With nonzero pending debt those same rows cannot justify tracking, and the modeled commit is refused. |

`begin?` is an admission policy for modeled histories. SQLite can execute
BEGIN even when this guard refuses. The guard alone does not identify
the image. The recovery theorems use the separate origin premise for
that purpose. No theorem reconstructs SQLite's private counters or
bridges a failed statement to a particular connection. A failed SQL
rollback, a storage error, or a changed catalog needs separate handling.

## Pinned observations

The fixtures put key 7 in both parents, 8 only in p and 9 only in q.
In an explicit transaction, insert one child referencing 99. Both
parents are missing. Both orders produce error 787, unchanged rows and
an empty `foreign_key_check` on a clean origin.

| Last clause in the CREATE | Deferred FK flag after refusal | Subsequent COMMIT | Full ROLLBACK |
| --- | --- | --- | --- |
| Deferred | 1 | Error 787, transaction stays open | Clears flag and ends transaction |
| Immediate | 0 | Accepted, transaction ends | Tested separately before COMMIT |

A separate run inserts a valid row first and rolls back directly after
the rejected insert. Both orders undo that earlier row. After a clean
rollback, BEGIN, a valid insert at the same rowid and COMMIT succeed.
A successful insert missing only the deferred parent instead produces
a real diagnostic and a refused commit in both orders. This history
exercises the engine's actual rollback and subsequent write.

With pre-existing orphans, full rollback returns the four original
diagnostics and a clear flag. SQLite accepts a fresh empty transaction.
The client declines a tracked restart. Independent model inputs with
nonzero counters are also declined, even if their pending sum is zero.

## Why the order matters in this fixture

The oracle checks the following EXPLAIN branches by parent root and
records the public [deferred FK status](https://sqlite.org/c3ref/c_dbstatus_options.html#sqlitedbstatusdeferredfks).
This is a Boolean observation. The source links below refer to the
hash-pinned SQLite 3.54.1 amalgamation.

1. [Child checks](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138754-L138810)
   follow the reverse clause chain. For each absent named alias,
   `NotExists` jumps to the [single-row failure path](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138281-L138297).
   The immediate path is `Halt 787 2`. The deferred path is
   [`FkCounter 1 1`](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L104087-L104098),
   adding one to the declared deferred counter. Both precede `Insert`.
   An earlier halt skips the increment.
2. This single-row path omits a statement transaction. The
   [journal condition](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90179)
   governs [saving counters](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L100572-L100592).
   [Statement abort](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90928-L90949)
   restores them [only for an open statement transaction](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90741-L90754).
3. [AutoCommit](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L100444-L100481)
   with operands (1, 0) checks the [deferred sum](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L90780-L90784)
   before closing. Operands (1, 1) take the full rollback path, which
   [resets both counters and the override](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L189902-L189905).
   The [status flag](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L25717-L25721)
   tests whether either deferred counter is positive. It supplies neither
   an exact count nor a recount of the stored rows.

These source observations explain the tested programs. They give no
general correspondence for statement abort, transaction recovery or
bytecode. No PRAGMA assignment resets debt during the traces.

## Reproduction

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Thms
bash tools/sqlite-foreign-key/check.sh --restart-only
```

The [oracle](../../../../../../tools/sqlite-foreign-key/restart.py)
reuses serialized in-memory images under both FK build defaults. Each
build runs 14 traces, covering both clause orders, both assignments of
mixed timing and two dirty origins. The
[driver](../../../../../../tools/sqlite-foreign-key/DistinctImageVectors.lean)
handles only supported model transitions. The test requires Linux,
CPython 3.11+ with dynamic SQLite, serialization and extension loading,
and a C compiler. A temporary [test extension](../../../../../../tools/sqlite-foreign-key/fk_status.c)
reads the public status flag from the same connection. Extension loading
is disabled again before each trace. No database file is written.
