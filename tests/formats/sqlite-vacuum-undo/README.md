# Single-file SQLite rollback trials

[Rollback.run](../../../Silmaril/Formats/Sqlite/Vacuum/Rollback/Defs.lean)
orders operations for a nonempty rollback database using DELETE journaling.
It takes an injected callback. It knows neither filenames nor SQL. The only
filesystem backend is in this test and creates a fresh private directory
per trial. There is no live publisher or change to VACUUM admission.

Run from the repository root with the pinned Lean toolchain, Python 3.10+
and a C compiler. The Unix tests need POSIX record locks, directory fsync
and a Lake process with stdin and stdout connected.

```sh
python3 -I tests/formats/sqlite-vacuum-undo/check.py --unix
```

The script builds with warnings as errors and checks the source ID of the
bundled SQLite 3.54.1 shell. Stock VACUUM supplies both fixture images.
We compare DDL, typed contents, user version and integrity before testing
the writer. The separate Lean undo encoder supplies all preimage pages,
including those beyond the new end. Without `--unix` the script only tests
hot-journal playback for five damaged images at each of three page sizes.

## Operations and failures

[Drive.lean](Drive.lean) forwards requests from the actual Lean controller
to the [Unix test backend](check.py). Only a complete effect receives a
positive acknowledgement. Any failure stops the schedule. The backend
holds the lock until the terminal result. It closes descriptors on exit
and never removes the journal as error cleanup.

| Operation | Meaning of a failed acknowledgement |
| --- | --- |
| Lock the [Unix byte range](../../../Silmaril/Formats/Sqlite/Locking/Defs.lean) in one exclusive request. Compare all locked bytes with the prepared source. | Refused. No write has been requested. |
| Exclusively create undo, write the full image with its first byte zero, sync the journal and sync its directory entry. | Database untouched. An inactive or preexisting journal may remain. |
| Activate by writing the first byte of the magic. | Inspect the journal. Activation may have taken effect. Database still untouched. |
| Sync and close the active journal, overwrite the database, truncate to the target length, sync the database. | Preserve undo for recovery. A database write or truncate may have taken effect. |
| Unlink the journal, then sync the directory. | Commit uncertain. A failed unlink can leave undo present or absent. A visible deletion need not be durable. |

Only final acknowledgement reports commit. The first-byte activation uses
the pinned pager's [hot-journal test](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L64124)
and [header reader](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L60586).
The other magic bytes and record count are in the synced body. Recovery
uses a separate injected reopen operation after lock release. For each
active journal the stock pager must first refuse a read-only open with
both files unchanged. A writable retry must replay the journal.

## Evidence and assumptions

The [ordering theorems](../../../Silmaril/Formats/Sqlite/Vacuum/Rollback/Thms.lean)
prove prefix composition with failure propagation for a lawful monad.
In the pure reply model, success requires every acknowledgement and the
first failure determines the returned operation. In particular, activation
follows both staging syncs, overwrite follows active-journal sync and
close, and unlink follows database sync. These are control-flow results.
They assume the backend tells the truth about completion.

The Unix suite checks the trace, failure class, journal and database bytes
before reopening, SQLite integrity, recovery VFS writes and syncs, inode
and final bytes. For each geometry it withholds acknowledgement before
and after every operation, writes short body and database prefixes and
simulates zero progress on the one-byte activation. It also tests an
existing SQLite reader, a reserved writer, stale source bytes, an existing
journal and successful commit. Injected sync errors are negative replies
around real calls. Unexpected OS errors fail the test.

The separate [playback trial](playback.c) registers a scratch VFS over
the pinned Unix implementation in a child process. Each trial starts
with a complete active journal and a synthetic oversized database.
It requires one injected error and the matching SQLite extended result
code. Journal sync and truncate failures precede any database change.
An interrupted page-two write leaves a truncated file with one and a
half pages restored. Database sync and journal deletion failures leave
the restored bytes visible. In all five cases the entire journal must
survive unchanged. A second process with the unmodified VFS must lock,
replay, sync and remove undo, pass full integrity and restore the
exact preimage on the same inode. The page sizes are 512, 4096 and
65536 bytes. This is a finite retry test with intact undo. It covers
neither torn or missing journal records nor repeated device failures.

A durable implementation would additionally require all of the following.

* A validated, immutable candidate and matching full undo for exactly the
  locked preimage. The starting database and its name are durable.
* Exclusive control of the directory, stable inode and sidecar names, no
  aliases, competing opens in the same process, WAL, hot or super-journals,
  or writers ignoring the Unix locks. Closing another descriptor for the
  same inode can release POSIX locks. The scratch backend retains its
  sole database descriptor.
* Correct short-write counts, ordered and reliable file and directory
  fsync, durable truncation on database sync, and atomic unlink. A
  journal header update must leave previously synced records intact.
  The actual device sector size and failure behavior must be compatible
  with the journal layout. Data writes must preserve the recoverable
  database inode and journal.
* Successful exclusive pager recovery before reuse if undo remains hot.
  Playback and retry rely on SQLite.

No theorem proves filesystem effects, journal replay, crash atomicity
or SQLite pager equivalence. The OS and its caches stay alive during the
trials. A process exit or kill cannot establish power-failure safety.
