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

One process starts with an empty `main` database and reads UTF-8 stdin through
EOF. All session state is discarded on exit. The only accepted database
argument is the literal `:memory:`. Other arguments fail before the driver
reads stdin or opens a path. SQLite is used only as a test oracle.

### Accepted SQL

```text
CREATE TABLE name (column type [PRIMARY KEY] [NOT NULL], …) [STRICT]
DROP TABLE name
INSERT INTO name [(column, …)] VALUES (literal, …) [, (literal, …) …]
SELECT (* | column, …) FROM name [WHERE key = integer] [ORDER BY key [ASC | DESC]]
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
literal. Input with NUL or invalid UTF-8 is rejected before execution.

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
- Indexes, joins, expressions, schema queries, file reopen, ATTACH/DETACH,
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
in the enclosing transaction. The driver continues after errors, reports
a summary on stderr and exits 1. An unsupported CREATE TRIGGER stops the
batch to avoid executing fragments of the trigger body.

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
python3 -I tests/formats/sqlite-shell/check_transactions.py
```

The [session tests](../../tests/formats/sqlite-shell/check_memory.py) exercise
typed rows, table isolation, statement errors and file refusal. The standalone
[transaction test](../../tests/formats/sqlite-shell/check_transactions.py)
compares the native session's output against the pinned SQLite library. The file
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
