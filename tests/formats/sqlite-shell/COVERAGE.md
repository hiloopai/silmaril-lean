# Native SQLite shell coverage

This matrix concerns one logical database and one connection at a time. Each
script reads stdin to EOF. Reopen checks start a fresh process after the first
one exits. ATTACH/DETACH, VFS switching, WAL and concurrent connections are
outside this suite. See the [query-family inventory](../../../docs/projects/databases/sqlite-query-coverage.md)
for library and proof coverage.

## Executable baseline

| Revision | Entry point | Observed boundary |
|---|---|---|
| main `e57bad28886473b84116ce8da533ef82b0658348` | [Reader and creator](../../../tools/sqlite-lean/SqliteLean.lean) | `create`, `schema`, `query` on the fixed two-page STRICT `sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)` image. `session` exits 2. |
| [#9640](https://github.com/hiloopai/silmaril-lean/pull/9640) `00949e05d5a80dbaf0b6428bd8b795d5e113a825` | `session FILE` | Adds [WriteProfile](../../../Silmaril/Formats/Sqlite/WriteProfile/Defs.lean) edits and transactions. Implicit schema, one JSON event per statement. A write to `:memory:` creates a literal file at this revision. |
| [#9900](https://github.com/hiloopai/silmaril-lean/pull/9900) `e528e1a80c62a00e411d5f596edbaeb004ca96d1` | `Session.WritableAdapter.Checks` | Library only. The VM scans, inserts with a fresh rowid and deletes by rowid. Faults preserve the committed store. No shell wiring, UPDATE, SQL transaction boundaries or explicit-key constraint layer. |
| [#10093](https://github.com/hiloopai/silmaril-lean/pull/10093) `535862ecf6be4464728909cbec6a3bdb1bc81411` | `session :memory:` | Fresh multi-table catalog over the logical store. Typed DDL and CRUD. No file sessions or transactions. |
| [#10098](https://github.com/hiloopai/silmaril-lean/pull/10098) `b826f80a993345b8e25e312e4a55ad50051280d7` | `session :memory:` | Corrects INSERT constraint priority on #10093. No file sessions or transactions. |
| [#10096](https://github.com/hiloopai/silmaril-lean/pull/10096) `8a4a34b69c590ff69bdcb44cfc473c4b69df6e99` | `session :memory:` | Adds transactions, savepoints and rollback of schema changes. No file sessions or transaction labels. |

The [#10093 grammar](https://github.com/hiloopai/silmaril-lean/blob/535862ecf6be4464728909cbec6a3bdb1bc81411/docs/projects/sqlite-shell.md#accepted-sql)
excludes LIMIT, explicit transactions and file mode. The [runtime smoke test](https://github.com/hiloopai/silmaril-lean/blob/535862ecf6be4464728909cbec6a3bdb1bc81411/tests/formats/sqlite-shell/check_memory.py)
also covers skipped empty frames, trigger rejection that stops the batch, and
file refusal. The differential results were identical at the earlier runtime
commit `0e49dfabb16c1ea0a78e2debef2ed79cefe9f230`.

The [#10096 controls](https://github.com/hiloopai/silmaril-lean/blob/8a4a34b69c590ff69bdcb44cfc473c4b69df6e99/docs/projects/sqlite-shell.md#transactions-and-savepoints)
build on `af583048aff1c2cbc187fc3d4c9e25fabc153c28`, which combines #10093
with the [#10091 savepoint stack](https://github.com/hiloopai/silmaril-lean/pull/10091).
The [adapter's own tests](https://github.com/hiloopai/silmaril-lean/blob/8a4a34b69c590ff69bdcb44cfc473c4b69df6e99/tests/formats/sqlite-shell/check_transactions.py)
cover 96 transaction frames and 147 keywords. This runner uses the SQLite
CLI and independent scripts.

The [existing reader tests](check.py) cover signed widths, exact image capacity,
schema, malformed images, sidecars, unsupported SQL and exit status.
The [logical writer tests](SqliteWriteProfile.lean) compare 17 VM snapshots
and change counts and reopen their encoded images. The 14 tests in #9640
check session events against literals and use SQLite to inspect persisted
files. The [matrix runner](check_matrix.py) also executes the SQL scripts
in SQLite, including statements that fail. Each engine is checked against
the same fixture observations on its own database.

The runner also has an opt-in mutation control. `--mutation-control` first
runs the ordinary profile, then perturbs one expected SQLite row observation
and one reader or session observation. The control passes only when those
intentional mutations make the runner fail. It is a guard for the harness,
not additional SQLite feature coverage.

The newer file-session and refusal checks belong to the runtime integration
branch, not this matrix branch. At #10099 commit
[`ccda308659`](https://github.com/hiloopai/silmaril-lean/commit/ccda308659d8a455ca5f65d3bc4526e43516e4ad),
`tests/formats/sqlite-shell/check_file.py` covers fresh and existing file
publication, refusal before file access, unchanged files on rejected input,
sidecar and oversize-leaf refusals, read-only sources, injected create/rename
failures, and reopened readback. This matrix does not restate those results
or make new claims for file mode beyond the #9640 fixed-table profile above.

Ordinary-file read work is tracked separately and is not native CLI coverage
here. The authoritative adapter verification is in
[#10178](https://github.com/hiloopai/silmaril-lean/pull/10178): 39
adapter-level SQLite 3.54.1 SELECT comparisons passed across clean ordinary
images, without new CLI routing. This matrix stays limited to runnable shell
oracle coverage. Successor end-to-end CLI checks should reuse those fixtures
and should not be reported as passing Lean or CLI cases until the comparison
actually runs.

## Fixture matrix

`ORACLE` means upstream SQLite matched the fixture. `PASS` identifies the
Lean operation checked. `GAP` means the selected profile does not test that
session script on Lean. `DIFF` reports a known diagnostic difference and
exits 1 after all fixtures run. Unexpected differences or missing commands
in required cases always fail.

| Fixture | Observations | main reader | #9640 file | #10093 memory | #10098 memory | #10096 memory-transactions |
|---|---|---|---|---|---|---|
| `statement-abort` | Integer above 2⁵³, NULL update of an absent vs present key, duplicate primary key, surviving transaction, commit, rollback without BEGIN | Committed rows and rowid lookup | PASS | GAP | GAP | PASS |
| `rollback-and-eof` | Pending UPDATE and DELETE, rollback, descending projection with LIMIT/OFFSET, empty seek, uncommitted deletion discarded on close | Committed rows and rowid lookup | PASS | GAP | GAP | GAP (LIMIT/OFFSET, file reopen) |
| `savepoints` | Nested SAVEPOINT, repeated ROLLBACK TO the same target, outer RELEASE commits, transactional DROP and rollback | GAP | GAP | GAP | GAP | PASS |
| `typed-ddl` | INTEGER, REAL including 1.0, Unicode TEXT with a quote and semicolon, NULL, empty TEXT vs empty BLOB, binary 00 FF 80, UPDATE and DELETE, second table dropped and recreated | GAP | GAP | PASS | PASS | PASS |
| `fresh-table` | Missing table on a fresh connection, STRICT schema, large primary key, NOT NULL, no partial insert when the second row conflicts | GAP | GAP | PASS | PASS | PASS |
| `quoted-any` | STRICT ANY preserves text with leading zeros, INTEGER, integral REAL, BLOB and NULL. Quoted names, doubled quotes, comments, EOF, and equal rowids in two tables | GAP | GAP | PASS | PASS | PASS |
| `constraint-priority` | A second row violates both the primary key and NOT NULL. Both engines discard both rows and continue | GAP | GAP | DIFF in error detail | PASS | DIFF in error detail |
| `transactional-ddl` | Replace a BLOB table with TEXT, fail a multi-row insert, undo the schema swap, invalidate a descendant, commit via END, roll back DROP, leave DELETE pending at EOF | GAP | GAP | GAP | GAP | PASS |
| `secondary-index` | CREATE INDEX, forced INDEXED BY lookup with duplicate keys, UPDATE and DELETE maintenance, lookup of the new key after reopen | GAP | GAP | GAP | GAP | GAP |

All nine scripts run in SQLite. Each SQLite file is reopened read-only for
exact `integrity_check` output and rows. All profiles also run the Lean reader
on two SQLite images. For the two file-session scripts the runner independently
checks Lean's image with SQLite, the Lean reader and a second Lean session.
The image must remain byte-for-byte unchanged during these reads.

Both memory profiles also run their selected scripts on SQLite's `:memory:`
database. The `memory` profile requires four scripts. The
`memory-transactions` profile adds three, with 51 frames including two
explicit creations of the fixed sample schema. The runner checks
`ok/transaction` for controls and `ok/schema` for DDL.

In `transactional-ddl`, rolling back to a quoted savepoint restores the
original column names, typed bytes and rows. The newer table and savepoint
must be gone. Subsequent INSERT and END still succeed. At EOF the memory
test sees the pending deletion and expects no extra event. Only the SQLite
file check observes committed rows on reopen.

Both memory profiles send consecutive statements on the same line and
omit the final terminator in `quoted-any`. Multi-row results have explicit
key ordering. The table left by `typed-ddl` must be absent in `fresh-table`.
The working directory must stay empty after every memory session.

The fixed-table reader uses [SeekRowid](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean).
All three memory revisions filter rows by integer key in the logical store.
None accepts LIMIT/OFFSET or file paths. Secondary indexes and a Lean
integrity pragma remain gaps in every session executable. These scripts
do not establish crash recovery, locking or physical query plans.

## Constraint priority

Run this input through `sqlite_lean session :memory:` and the pinned
`sqlite3 -batch :memory:` via stdin.

```sql
CREATE TABLE t(i INTEGER PRIMARY KEY, v TEXT NOT NULL);
INSERT INTO t VALUES (1, 'keep');
INSERT INTO t VALUES (2, 'undo'), (1, NULL);
SELECT * FROM t ORDER BY i;
```

SQLite reports `NOT NULL constraint failed: t.v`. The pinned #10093 and
#10096 binaries report `UNIQUE constraint failed: t.i`. Their
[`insertRow`](https://github.com/hiloopai/silmaril-lean/blob/535862ecf6be4464728909cbec6a3bdb1bc81411/tools/sqlite-lean/SqliteSession/Database.lean#L114-L135)
checks key uniqueness first. [#10098 checks NOT NULL first](https://github.com/hiloopai/silmaril-lean/blob/b826f80a993345b8e25e312e4a55ad50051280d7/tools/sqlite-lean/SqliteSession/Database.lean#L121-L137)
and matches SQLite. All three shells and SQLite discard the entire INSERT,
return only `(1, 'keep')` on the next SELECT and exit 1 for the SQL error.

The unchanged `memory` runner passes all four fixtures and exits 0 on
#10098 without an override. On #10093 it reports `DIFF` and exits 1, as
does `memory-transactions` on #10096. `--allow-known-differences` permits
this exact diagnostic on this statement and still prints `DIFF`. All other
observations, including final rows, remain mandatory.

## Oracle and reproduction

Use Linux x86-64, Python 3 and the pinned [Lean toolchain](../../../lean-toolchain)
(4.37.0-nightly-2026-11-05, `67dafde474fbaf278d6d7f822068549bf6e532fa`).
The shared `check.oracle` verifies both [SHA-256 hashes](../../../corpus/elf/sqlite/x86_64/SHA256SUMS)
and sets the library path only for the oracle. The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json)
records the compiler, flags and [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
(SHA-256 `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`).
The runner requires this exact `sqlite_source_id()`.

```text
2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
```

Only the tests invoke upstream SQLite. The oracle uses `-quote -header`
to distinguish text, binary, NULL and numeric cells, including column names
for empty results. It checks `changes()`, diagnostics by input line and exit
status. All session profiles check ordered JSON events, SQL, columns,
cell types (including `{"blob":"FF00"}`), change counts, error details, stderr
and exit status. The file profile uses the corresponding WriteProfile error
constructors. The memory profiles check SQLite's message text for the
constraint, table and transaction errors in these scripts.

Run from the repository root with the runner present.

```sh
lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
python3 -I tests/formats/sqlite-shell/check.py
python3 -IB tests/formats/sqlite-shell/check_matrix.py
python3 -IB tests/formats/sqlite-shell/check_matrix.py --mutation-control
lake build --wfail sqlite_image_lean sqlite_write_profile_tests
python3 -I tests/formats/sqlite-shell/check.py --writer
```

For the other revisions use separate checkouts. Keep the runner on this
branch and pass the path to the executable under test.

```sh
runner="$PWD/tests/formats/sqlite-shell/check_matrix.py"
git fetch origin pull/9640/head pull/9900/head pull/10093/head
git worktree add --detach ../sqlite-9640 00949e05d5a80dbaf0b6428bd8b795d5e113a825
git worktree add --detach ../sqlite-9900 e528e1a80c62a00e411d5f596edbaeb004ca96d1
git worktree add --detach ../sqlite-memory 535862ecf6be4464728909cbec6a3bdb1bc81411
(
  set -e
  cd ../sqlite-9640
  lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
  python3 -I tests/formats/sqlite-shell/check.py
  python3 -I tests/formats/sqlite-shell/check_session.py
  python3 -IB "$runner" --profile file --shell .lake/build/bin/sqlite_lean
)
(cd ../sqlite-9900 && lake build --wfail +Silmaril.Machine.SQLite.Session.WritableAdapter.Checks)
(
  set -e
  cd ../sqlite-memory
  lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
  python3 -I tests/formats/sqlite-shell/check.py
  python3 -I tests/formats/sqlite-shell/check_memory.py
  python3 -IB "$runner" --profile memory --shell .lake/build/bin/sqlite_lean
)
```

Run the same memory profile against the corrected #10098 binary.

```sh
runner="$PWD/tests/formats/sqlite-shell/check_matrix.py"
git fetch origin b826f80a993345b8e25e312e4a55ad50051280d7
git worktree add --detach ../sqlite-10098 b826f80a993345b8e25e312e4a55ad50051280d7
(
  set -e
  cd ../sqlite-10098
  lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
  python3 -I tests/formats/sqlite-shell/check.py
  python3 -I tests/formats/sqlite-shell/check_memory.py
  python3 -IB "$runner" --profile memory --shell .lake/build/bin/sqlite_lean
)
```

For #10096, run the following from the repository root. The last command
reports the known `constraint-priority` difference. Add
`--allow-known-differences` to allow that diagnostic and require every
transaction observation to match.

```sh
runner="$PWD/tests/formats/sqlite-shell/check_matrix.py"
git fetch origin 8a4a34b69c590ff69bdcb44cfc473c4b69df6e99
git worktree add --detach ../sqlite-tx 8a4a34b69c590ff69bdcb44cfc473c4b69df6e99
(
  set -e
  cd ../sqlite-tx
  lake --wfail build sqlite_lean
  python3 -I tests/formats/sqlite-shell/check_transactions.py
  python3 -IB "$runner" --profile memory-transactions --shell .lake/build/bin/sqlite_lean
)
```
