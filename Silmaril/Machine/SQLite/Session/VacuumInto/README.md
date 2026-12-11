# Detached VACUUM INTO host protocol

[VacuumInto](Defs.lean) checks reports about a single invocation. It has
no file operations, publisher callback or SQL route. It consumes the
[detached candidate](../../../../Formats/Sqlite/Vacuum/Detached/README.md)
and the existing [session publication law](../Publication/Defs.lean).
The profile is one canonical STRICT WITHOUT ROWID table, catalog key 1,
roots 2 → 3, NONE → INCREMENTAL, 512 → 1024 bytes, zero reserve.

## Phases

1. `preflight` requires autocommit and explicit INTO before considering
   an open report. The caller resolves main, the text destination and
   effective PRAGMAs. Other SQL preconditions, including active statements,
   remain outside the model.
2. `checkOpen` checks the requested name, **independently supplied** object
   keys, prior state and current size zero. `none` reports creation from
   absence. `some (file, 0)` reports the same existing empty object.
   Populated, substituted and source objects fail. The SQLite link rule
   allows multiple names. The single-link rule isolates one stricter check
   of the [snapshot CLI](../../../../../tools/sqlite-vacuum-lean/SqliteVacuumLean.lean).
   Neither rule describes the entire CLI or changes its empty-file options.
3. `admit` checks the granted source key and binds its bytes. BUSY returns
   the open report and separately observed residue. It cannot produce an
   admitted state. `prepare` calls the existing pure builder with exactly
   this source and request. A preparation stop retains the last observed
   empty destination.
4. `attempt` fixes the inner baseline to **present empty** in both cases.
   `finish` takes a receipt containing the file key, actual attempt,
   acknowledgment and before/after byte views. It checks the exact
   destination, baseline, candidate and `Ack.Valid`. Lawful refusal
   records the observed residue. A missing or inconsistent report is
   unconfirmed. Only a lawful installation returns an `Installed` value.

Stops describe observations at the indicated phase. No cleanup is
ordered. An unknown outcome cannot justify an unchanged-target refusal.
In particular, BUSY after creation can leave an empty file, even though
the inner publisher was never called.

## Proof boundary

[Installed.replay](Thms.lean) requires `Rely` over the host's observation
interval. It identifies the distinct destination and selected source at
completion, the unchanged source bytes, empty target at publication
entry, exact installed bytes and successful detached replay for the
effective request. `Rely.origin` distinguishes the two admissible
histories. `created_not_refusal` rules out treating absent → empty
as a lawful session refusal.

The missing host API must authenticate the request, preflight and
open observations, grants and receipt for this invocation. Keys must
identify underlying objects across aliases and remain valid throughout
use. An inode reused after close, a different path spelling or a
different handle for the same file is insufficient. The model relies
on stable name binding from open through acknowledgment, a consistent
post-PRAGMA image under source read access from acquisition through
acknowledgment, and exclusive destination access during installation.
The host must account for sidecars, other protected files and races.
No reported key, boolean or endpoint hash establishes those assumptions.
No rollback, atomic visibility, sync, cleanup or durability theorem.

## Reproduce

Base `9f28930f6929cba84978b3113b6e78959af931ab`. The Publication
subtree `dc878431f277c980eb121ed59f727510186edcf2` also appears on
main at `594879432008f087a39f36a3a2e5a61c79bef9bc`.

```sh
lake build --wfail Silmaril.Machine.SQLite.Session.VacuumInto.Thms Silmaril.Machine.SQLite.Session.Publication.Model.Checks
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
tmp=$(mktemp -d)
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$src" "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
python3 -I tests/formats/sqlite-vacuum/into_protocol.py "$tmp/sqlite3"
```

The [Unix trace test](../../../../../tests/formats/sqlite-vacuum/into_protocol.py)
uses SQLite 3.54.1 and the pinned 480-row fixture. Absent, empty and
multiply linked empty destinations succeeded. A second process took
EXCLUSIVE after the PRAGMAs. Both absent and empty destinations ended
empty on SQLITE_BUSY. Explicit BEGIN failed before destination open.
See [sqlite3RunVacuum](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L162343-L162464)
for the order of preflight, ATTACH, size check and source transaction.

The [Lean test](../../../../../tests/formats/sqlite-vacuum/IntoProtocol.lean)
consumes selected trace observations and sampled device/inode pairs.
It checks stock replay separately. Only the pure session model supplies
receipts for the native candidate. Substituting a replayable stock file
fails the exact-byte check. The samples do not prove the host relies.
