# SQLite shell in Lean

## In-memory SQL sessions

```sh
lake build --wfail sqlite_lean
.lake/build/bin/sqlite_lean session :memory: <<'SQL'
CREATE TABLE books(id INTEGER PRIMARY KEY, title TEXT NOT NULL) STRICT;
CREATE TABLE covers(price REAL, bytes BLOB);
INSERT INTO books(title) VALUES ('It''s a book'), ('Draft');
INSERT INTO covers VALUES (7.25, X'00FF');
UPDATE books SET title = 'Revised' WHERE id = 1;
DELETE FROM books WHERE rowid = 2;
SELECT * FROM books;
SELECT rowid, price, bytes FROM covers;
SQL
```

The literal `:memory:` starts an empty `main` database and reads UTF-8 stdin
through EOF. All session state is discarded on exit. A path selects the
[packed file session](#packed-file-sessions). Both run natively in Lean.
SQLite is used only as a test oracle.

### Accepted SQL

```text
CREATE TABLE name (column type [PRIMARY KEY] [NOT NULL], …) [STRICT]
DROP TABLE name
INSERT INTO name [(column, …)] VALUES (literal, …) [, (literal, …) …]
SELECT (* | column, …) FROM name [WHERE key = integer] [ORDER BY key [ASC | DESC]]
    [LIMIT count [OFFSET skip] | LIMIT skip, count]
UPDATE name SET column = literal WHERE key = integer
DELETE FROM name WHERE key = integer
BEGIN [DEFERRED | IMMEDIATE | EXCLUSIVE] [TRANSACTION]
(COMMIT | END) [TRANSACTION]
ROLLBACK [TRANSACTION] [TO [SAVEPOINT] name]
SAVEPOINT name
RELEASE [SAVEPOINT] name
```

Separate statements with semicolons. The last semicolon is optional.
The [batch reader](../../tools/sqlite-lean/SqliteSession/Input.lean) ignores
empty statements and accepts `--` and `/* … */` comments. Names are ASCII
case-insensitive. Bare names match `[A-Za-z_][A-Za-z_0-9]*`. Use double
quotes for keywords or other names and single quotes for text. Double the
enclosing quote to escape it. Semicolons within quotes or comments are
literal.

Both session modes read and check the entire script before opening a file
or executing any frame. One UTF-8 byte-order mark (`EF BB BF`) at byte zero
is removed, including from the SQL echoed in JSON. Inside quotes or comments
U+FEFF is ordinary data. Any other unquoted BOM, invalid UTF-8 or NUL rejects
the whole batch with exit 1, a diagnostic on stderr and no JSON.

Outside quotes and comments the framer accepts printable ASCII and SQL
whitespace (space, tab, newline, carriage return and form feed). It rejects
vertical tab, unquoted parameter prefixes (`$`, `:`, `@`, `#`), a semicolon
inside parentheses and a bare `/*` at EOF. These restrictions prevent
ambiguous token boundaries from exposing executable fragments. The shared
`SqliteSession.frames` returns an error or an array ending at the first trigger header or EOF.

- Types are `INTEGER`, `REAL`, `TEXT` and `BLOB`. `ANY` requires `STRICT`.
  Literals are NULL, signed 64-bit decimal integers, finite decimal REALs,
  quoted text and even-length hex blobs such as `X'00ff'`. REAL literals
  start and end in a digit after the optional sign and may use an exponent.
  Numbers are limited to 400 characters after the sign and an adjusted
  exponent magnitude of 400. REAL parsing uses Lean's decimal-to-binary64
  conversion and normalizes signed zero.
- Even without `STRICT`, type admission is conservative. INTEGER, TEXT and
  strict BLOB accept only their own storage class or NULL. REAL also accepts
  integers, converting to binary64. Non-strict BLOB and strict ANY preserve
  all classes. Other SQLite affinity conversions are unsupported.
- `key` is `rowid` or the single optional `INTEGER PRIMARY KEY` column.
  Omitted insert columns default to NULL. A NULL or omitted primary key
  allocates 1 for an empty table or the largest rowid plus 1. Duplicate
  keys, allocation past the signed maximum, rowid changes and columns that
  shadow rowid names are refused. Scans default to ascending rowid.
- Both session modes apply [LIMIT](https://sqlite.org/lang_select.html#the_limit_clause)
  after filtering and ordering. For example, `ORDER BY id DESC LIMIT 2 OFFSET 1`
  and `ORDER BY id DESC LIMIT 1, 2` both skip the highest key and return
  up to two rows. A negative count removes the upper bound. A negative
  offset skips nothing. A zero count or an offset past the last row returns
  the selected column names with no rows.
- Both bounds must be signed 64-bit decimal integer literals with at most
  400 digits and any sign attached to the digits. The parser checks both
  bounds and the evaluator binds all names even for `LIMIT 0`. Standalone
  `OFFSET`, expressions, parameters, REALs, numeric strings and NULL bounds
  are unsupported. The fixed `query` command keeps its [own grammar](#fixed-sample-files).
- Indexes, joins, expressions, schema queries, ATTACH/DETACH,
  WAL, locking and VFS selection are outside this profile.

### Transactions and savepoints

The [session stack](../../Silmaril/Machine/SQLite/Session/Savepoint/Defs.lean)
holds snapshots of the entire catalog and row store. Reads see pending
edits. Rollback restores dropped tables and removes newly created ones.
The connection keeps root allocation monotone across rollbacks.
All BEGIN modes have identical behavior on this single connection.
Transaction labels after `TRANSACTION` are unsupported.

Savepoint names also accept single quotes, backticks, brackets, empty quoted
names and SQLite's keyword fallback in name position. The newest matching
name shadows older ones. `ROLLBACK TO` removes descendants and keeps the
target. `RELEASE` removes the target and its descendants, retaining their
writes. Releasing the savepoint that opened the transaction commits it.
Releasing the last mark inside BEGIN leaves the transaction open.
Closing the session discards unfinished work without an extra output line.
See [SQLite's savepoint rules](https://sqlite.org/lang_savepoint.html).

```sql
BEGIN;
CREATE TABLE t(v INTEGER);
INSERT INTO t VALUES (1);
SAVEPOINT "edit;1";
DROP TABLE t;
ROLLBACK TO "edit;1";
RELEASE "edit;1";
SELECT * FROM t;
COMMIT;
```

The last two lines of output are

```json
{"sql":"SELECT * FROM t;","kind":"rows","detail":{"columns":["v"],"rows":[[1]]}}
{"sql":"COMMIT;","kind":"ok","detail":"transaction"}
```

### Results and errors

Each statement emits one JSON line with `sql`, `kind` and `detail`.

| Kind | Detail |
| --- | --- |
| `ok` | `"schema"` for CREATE or DROP, `"transaction"` for a transaction or savepoint control |
| `changed` | Decimal count as a string, including `"0"` for an absent key |
| `rows` | Ordered `columns` and `rows`. Cells are JSON null, integer, floating-point number, string or `{"blob":"00FF"}`. |
| `error` | Diagnostic string |

The [execution function](../../tools/sqlite-lean/SqliteSession/Database.lean)
binds names in the writable VM's catalog and applies
[`Session.WriteAdapter`](../../Silmaril/Machine/SQLite/Session/WriteAdapter/Defs.lean)
operations directly to its logical store. It does not compile SQL to bytecode.
The driver buffers the batch and uses ordered lists of rows, so this profile
is intended for small scripts.
Only successful statements publish a new database. Failure in any row of an
INSERT discards the entire insert and preserves earlier work and savepoints
in the enclosing transaction. The driver continues after ordinary errors, reports
a summary on stderr and exits 1. Before dispatch, the framer checks for
CREATE TRIGGER using the same comment-stripped input, whitespace and keyword
parser as ordinary statements. It recognizes TEMP, TEMPORARY, EXPLAIN and
EXPLAIN QUERY PLAN prefixes. A trigger header emits one error and stops the
batch before any body fragment or later statement runs.

## Packed file sessions

Use `session DATABASE` on Linux only with exclusive access to the database
and a stable, trusted local directory. Close all other connections first.
This example creates a fresh fixture, commits two tables, then reads both
in another process.

```sh
(
set -eu
shell=.lake/build/bin/sqlite_lean
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
"$shell" session "$d/books.db" <<'SQL'
BEGIN;
CREATE TABLE books(id INTEGER PRIMARY KEY, title TEXT NOT NULL) STRICT;
CREATE TABLE covers(bytes BLOB) STRICT;
INSERT INTO books VALUES (1, 'First');
INSERT INTO covers VALUES (X'00FF');
SAVEPOINT draft;
UPDATE books SET title='Second' WHERE id=1;
ROLLBACK TO draft;
COMMIT;
SQL
echo 'SELECT * FROM books; SELECT * FROM covers;' | "$shell" session "$d/books.db"
)
```

The second process returns the title `First` and the blob `{"blob":"00FF"}`.
The session grammar, result lines and error status above apply. File mode
adds the following restrictions.

- An absent path starts with no tables. Only a committed edit creates the
  file. A zero-byte file or an unsupported image fails before any frame runs,
  with exit 1, a diagnostic on stderr and no JSON.
- The [checked catalog](../../Silmaril/Formats/Sqlite/File/LeafCatalog/README.md)
  admits a packed 512-byte schema leaf and one packed 512-byte leaf per
  STRICT table. The session requires finite REALs and forbids rowid shadowing.
  Identifiers must match `[A-Za-z_][A-Za-z0-9_]*` even when quoted. The
  stored CREATE text must match the codec's quoted dialect or the exact
  unquoted sample below. Indexes, other schema objects, freeblocks, freelists,
  interior pages, overflow, auto-vacuum and WAL are unsupported.
- Every edit must fit immediately, even inside BEGIN or a savepoint.
  The [driver](../../tools/sqlite-lean/SqliteSession.lean) stages the entire
  checked encoding alongside the logical snapshot. An oversize or otherwise
  invalid statement leaves the previous rows, schema and marks intact.
- The [snapshot adapter](../../tools/sqlite-lean/SqliteSession/LeafSnapshot.lean)
  preserves imported SQL by logical root, including `INT`. New and recreated
  tables get quoted SQL. Rollback never lowers the allocation floor. On disk
  the roots and schema rowids are dense in surviving creation order. Reopening
  starts a new allocator. The schema cookie advances once per surviving DDL
  statement. The change counter and its validity word advance once per
  publication. Both counters use 32-bit arithmetic and start at zero for an
  absent file. User version, application ID and SQLite writer version are
  carried through, with zero defaults for new databases.

### Publication and failure

An autocommit write, dirty COMMIT/END or dirty outermost RELEASE publishes
before the driver installs its new committed state or emits success for that
frame. Inside a transaction, statement results describe pending work.
Failed publication emits an error and preserves the entire previous state,
including any open transaction and marks. A later statement can retry or
roll back. Any error still makes the batch exit 1.

If a file session cannot parse a frame starting with the unquoted word
`BEGIN` or `SAVEPOINT`, it emits the usual error and stops the batch. For
example, `BEGIN TRANSACTION label;` is unsupported. Later edits must never
run in autocommit because the intended transaction did not open. The check
uses the control parser's case-insensitive first word after comment removal.
An execution error such as a nested, syntactically valid `BEGIN` still
allows subsequent statements to run. In `:memory:`, opener parse errors
also allow continuation.

EOF or a batch stop discards pending work and keeps earlier commits.
Reads, empty transactions, rollbacks, zero-row edits and failed statements
do not rewrite the database.
An UPDATE matching a row reports `"1"` even when the value is unchanged.
It dirties the transaction and, if committed, replaces the file with mode
`0600` and advances the change counter.

The [file boundary](../../tools/sqlite-lean/SqliteSession/SnapshotFile.lean)
rejects symlinks in the path, nonregular or multiply linked files, missing
parents, `..`, colons (including URI spellings), and reserved sidecar or
staging suffixes. It checks for `-journal`, `-wal` and `-shm` entries,
including dangling links. It creates `DATABASE.sqlite-lean-stage`
exclusively, sets mode `0600`, writes, flushes and compares a bounded readback
with the checked bytes. An occupied staging name blocks publication and is
left alone.

Before rename, the driver checks the path and sidecars again. For an existing
file it checks effective read/write access without truncation and compares
the bytes and modification time with the last snapshot. The
[pinned Lean runtime](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/runtime/io.cpp#L1226-L1288)
uses `rename` to replace the file or `renameat2(RENAME_NOREPLACE)` to
create it. An unsupported syscall fails the statement. The resulting file
is a new inode with mode `0600`. Previous ownership, access permissions,
ACLs and extended attributes are not preserved.

These checks do not lock the database or compare inode identity. Path
inspection and replacement can race. Concurrent SQLite, other writers and
untrusted directories are unsupported. There is no journal, recovery,
`fsync` or crash-durability guarantee. An interruption or cleanup failure
can leave a staging file. If removal fails, the diagnostic includes both
the publication error and the cleanup error. The driver never recovers
from a staging file automatically.

### Profile selection

The fixed `create`, `query` and `schema` commands retain their own profile.
The generic session can edit an admitted sample and preserve its CREATE
text. It never synthesizes a sample on a new path or falls back to the
fixed SELECT parser. Recreating a table named
`sample` produces quoted SQL, which the fixed reader does not accept.

## Fixed sample files

```sh
lake build --wfail sqlite_lean
.lake/build/bin/sqlite_lean create sample.sqlite -- -7 100 4 -91
.lake/build/bin/sqlite_lean schema sample.sqlite
.lake/build/bin/sqlite_lean query sample.sqlite \
  'SELECT id, amount FROM sample ORDER BY id LIMIT 3;'
printf '%s\n' 'SELECT * FROM sample ORDER BY id;' | .lake/build/bin/sqlite_lean query sample.sqlite
```

The immutable query mode reads a regular, fixed SQLite snapshot and writes a JSON object
with ordered `columns` and integer `rows`. Its table profile is exactly one
table declared as follows.

```sql
CREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT
```

The file must have two 512-byte pages, UTF-8, no reserved space or freelist,
and packed table leaves. The catalogue must contain the exact CREATE text.
The row decoder checks the serialized NULL placeholder for the rowid alias
and requires an INTEGER amount. Query and schema commands refuse journal,
WAL and shared-memory sidecars at the supplied and canonical paths.
The caller supplies a stable snapshot. There is no live snapshot acquisition,
locking, or recovery.

`query DATABASE [SQL]` takes one SELECT. Omit the SQL argument to read one
UTF-8 SELECT from stdin through EOF. An argv query leaves stdin unread.
Query mode runs one statement per process.
`schema DATABASE` prints the validated CREATE statement followed by a
semicolon and newline.

The SELECT profile accepts `*`, either column, or both
columns in either order, optional `WHERE id = <signed 64-bit integer>`,
optional `ORDER BY id [ASC|DESC]`, and optional `LIMIT n [OFFSET n]` with decimal
natural numbers. Keywords and these unquoted identifiers are case
insensitive. A final semicolon is optional. The default scan order is
ascending rowid. Descending order reverses the bounded scan before LIMIT
and OFFSET. Write SQL, other unsupported SQL and malformed images produce
a nonzero status and no JSON result.

`create OUTPUT [ROWID AMOUNT ...]` uses the same checked encoder as
`sqlite_image_lean`. It takes explicit signed 64-bit integer pairs for
the fixed table. Zero pairs create an empty table. Invalid pairs, duplicate
rowids and page capacity errors fail before the output is opened. On Linux,
exclusive creation refuses an existing final path, including a dangling
symlink. The caller supplies a stable parent directory. The command
flushes the handle, and an I/O error after creation can leave a partial
file. The command creates a fresh image. SQL writes to existing images,
journaling, crash recovery and durability are outside this profile.
[Checked SQLite images](sqlite-image.md)

The command grammar and help use `Silmaril.Cli.Command`. Put `--` before
negative positional values. Existing `--immutable DATABASE SQL` and
`--create OUTPUT [ROWID AMOUNT ...]` invocations retain their argument
roles, including bare signed values for legacy creation. Success exits
`0`. The front end reports usage errors on stderr with status `2`. The
driver reports SQL, database and I/O errors on stderr with status `1`.
Legacy requests retain the Lean runtime's request error text.
Failed requests emit no result on stdout. Successful creation is silent.
[CLI framework](cli.md)

The VM executes a table scan or rowid seek. Projection and slicing are
applied to its result. Its value and table-read interfaces depend only on
Lean and the existing public bytes API. Lean checks correspondence of
instruction execution with its step relation and existence of finite
traces for fuel-bounded runs. The VM and proofs are by Jad-Elkhaleq
Ghalayini, distributed under this repository's MIT license. The native
differential checks do not establish equivalence of the entire SQL parser,
the C VDBE, or SQLite's storage implementation.

```sh
make check CHECK_TARGETS=sqlite_lean
lake --wfail build +Silmaril.Formats.Sqlite.Shell.RowLimit.Thms
python3 -I tests/formats/sqlite-shell/check_limit.py
python3 -I tests/formats/sqlite-shell/check_transactions.py
python3 -I tests/formats/sqlite-shell/check_file.py
tests/formats/sqlite-session-snapshot/run.sh
```

The [row limit theorems](../../Silmaril/Formats/Sqlite/Shell/RowLimit/Thms.lean)
characterize each retained position in an ordered list. The
[LIMIT test](../../tests/formats/sqlite-shell/check_limit.py) compares
both sessions to the pinned SQLite CLI and checks that reads preserve the
packed file's contents, inode, modification time and directory entries.

The [session tests](../../tests/formats/sqlite-shell/check_memory.py) exercise
typed rows, table isolation, statement errors and invalid arguments. The standalone
[transaction test](../../tests/formats/sqlite-shell/check_transactions.py)
compares the native session's output against the pinned SQLite library.
The [file session test](../../tests/formats/sqlite-shell/check_file.py)
uses fresh fixtures, separate processes and the hash-checked SQLite shell on
Linux x86-64. Add `--trace` with `strace` installed to check rename/output
ordering, inject rename failures and retry COMMIT. The fixed file
regression compares native-created and Lean-created images with the
actual Lean shell and pinned SQLite 3.54.1. It checks typed rows, page
metadata and `integrity_check`, including an exact-fit mixed-width leaf.
The front-end tests also cover argv and stdin queries, schema text, help,
exact exit classes, invalid inputs, existing files, symlinks and competing
creates at the same path.
[SQLite source and artifact provenance](../../corpus/sqlite/package.toml)

The opcode descriptions were cross-checked against public SQLite
`src/vdbe.c` at `1e4e45df2465b56feeccc75f413be502768f95a9`,
SHA-256 `76c12ba1355923bab5a54244e2bad2ab4643f2d319df627d5266c0a8f0661658`.
[Pinned VDBE reference](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/vdbe.c)
