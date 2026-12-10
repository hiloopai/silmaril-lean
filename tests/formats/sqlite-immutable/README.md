# Immutable SQLite session reads

Import [SqliteCreate.Session.ImmutableSnapshot](../../../tools/sqlite-lean/SqliteCreate/Session/ImmutableSnapshot.lean).
The adapter takes one clean, initialized main database image and a pure scan.
The caller must establish a stable snapshot and exclude WAL and hot journals.
The adapter has no file operations, session edits or publication path.

The session modules use the `SqliteSession` namespace. The complete binding is

```lean
import SqliteCreate.Session.ImmutableSnapshot
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs

open SqliteSession
open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree

def readSnapshot (bytes : Silmaril.Formats.Bytes) :
    Except String (ImmutableSnapshot Rowid.Cursor) := do
  let some image := File.parse? bytes | throw "invalid SQLite image"
  ImmutableSnapshot.ofImage image (fun root => Rowid.openCursor image root) Rowid.Cursor.next

def runSelect (snapshot : ImmutableSnapshot Rowid.Cursor) (frame : Frame) :
    Except String SqliteSession.Result := do
  let stmt ← frame.parse
  snapshot.query stmt
```

Bind the opener to the same image passed to `ofImage`. For custom limits,
supply `fun root => Rowid.openCursor image root limits`. Physical errors are
converted with `Repr`. The alternative `ImmutableSnapshot.open` accepts a
pure `Scan C` with string errors. Both paths check ordering and decode each
record as the cursor advances. Only SELECT statements are accepted.

Opening consumes root 1. Query `sqlite_schema` or `sqlite_master` for the five
original fields, including NULL SQL for automatic indexes. Explicitly project
`rowid` to see the original schema keys. Opening checks record shape, ordering,
names and root bounds. It does not validate all schema SQL, tree ownership or
the rest of the file.

A table SELECT binds the complete stored CREATE before scanning its root.
The [session SELECT grammar](../../../docs/projects/databases/sqlite-shell.md#accepted-sql)
allows projection, integer key equality and key ordering. The immutable reader
recognizes `rowid`, `_rowid_`, `oid` and the INTEGER PRIMARY KEY alias.
It materializes the whole scanned table even for a key lookup. Errors anywhere
in that scan fail the query. Text must decode in the header encoding.

- Only an inline, exactly INTEGER PRIMARY KEY without DESC aliases the key.
  Its stored slot must be present and NULL. INT and the inline DESC exception
  retain their stored values.
- Ordinary type names follow [SQLite affinity](https://sqlite.org/datatype3.html#determination_of_column_affinity).
  Stored classes are preserved except for compact REALs and NaNs. Missing
  trailing slots use NULL or a supported literal default. Explicit NULL stays
  NULL. Supported defaults are NULL, blobs, signed decimal integers and text
  under TEXT or BLOB affinity. STRICT ANY preserves the stored class.
- Inline NULL, NOT NULL, UNIQUE, COLLATE and AUTOINCREMENT are recognized.
  Unsupported declarations fail by table name. These include table-level
  constraints, generated columns, rowid shadowing, expressions as defaults,
  foreign keys, CHECK, virtual and WITHOUT ROWID tables. Views, triggers and
  indexes remain catalog metadata. Index contents are never scanned.

## CLI binding

`sqlite_lean immutable DATABASE [SQL]` is an opt-in read-only binding for the
same adapter. If `SQL` is omitted it reads a UTF-8 script from stdin. The command
opens the main image bytes once, rejects `-journal`, `-wal` and `-shm` sidecars,
requires a clean rollback-journal-format header, opens `sqlite_schema` through
`ImmutableSnapshot.ofBytes` and the image-bound rowid cursor, and emits the
session JSON result format for each frame. Transaction/control statements and
all edits are reported as errors; there is no publication path and no call into
the C SQLite runtime.

This is a trusted, quiescent-source path for repeatable queries. It does not
claim directory safety against ambient attackers, file locking, recovery,
integrity checking, snapshot isolation while a writer is active, WAL support,
or arbitrary schema/query support.

## Boundary for logical proofs

Import [SqliteCreate.Session.LogicalCatalog](../../../tools/sqlite-lean/SqliteCreate/Session/LogicalCatalog.lean)
to work on finite data without a cursor. Import `SqliteCreate.Session.ImmutableSnapshot`
for the connection to bytes. The complete catalog check is

```lean
def checkedCatalog (bytes : Silmaril.Formats.Bytes) : Except String LogicalCatalog := do
  let snapshot ← ImmutableSnapshot.ofBytes bytes
    (fun img root => Rowid.openCursor img root) Rowid.Cursor.next
  snapshot.materialize
```

Use `checkedCatalog bytes = .ok db` as the success hypothesis. To keep the
intermediate witness, retain the following equalities separately.

| Evidence | Meaning |
| --- | --- |
| `File.parse? bytes = some image` | Header and page bounds passed. `ImmutableSnapshot.ofBytes_eq_ofImage` rewrites the bytes opener to the image opener with the same cursor operations. |
| `ImmutableSnapshot.ofImage image (start image) next = .ok s` | The schema scan finished and passed the catalog checks. No user root has been checked yet. |
| `s.readTable name = .ok t` | This name resolves to a fully decoded `LogicalTable`. `ImmutableSnapshot.query_of_readTable` reduces the adapter SELECT to `t.select columns test order`. |
| `s.materialize = .ok db` | Every table decoded. `db.schema` retains every schema row and `db.tables` contains the table observations in schema order. One unsupported table fails this check, even if another named read succeeded. |
| `db.rootRows t.table.root = some t.rows` | `LogicalCatalog.database_of_rootRows` gives `db.database 0 t.table.root = some (ReadModel.ofList t.rows)` for the read-only VDBE. |

The logical structures are constructible data. Retain the successes needed
for the theorem, including the root correspondence when moving from a named
read to the VM. No equality between an arbitrary logical catalog and file
contents follows from the types alone.

### Assumptions for lifting a logical SELECT

- **Source and coverage.** Supply a stable, clean image and a faithful opener
  and step function for that image. A successful cursor must enumerate every
  record of its root exactly once, through EOF. The adapter checks signed key
  order but cannot detect an omitted record in an abstract cursor. File-wide
  integrity, index consistency and recovery are separate obligations.
- **Storage and affinity.** `t.rows` is a `List (Int × List Value)` with
  signed 64-bit rowids and declaration-order values. Each `Value` retains
  its storage class, including binary64 bits and distinct TEXT, BLOB and NULL.
  Use `t.table.columns` for names and alias flags and `t.info` for resolved
  affinity, collation name and missing-slot default. Each `Column.declared`
  retains the type spelling from the comment-stripped DDL, including case,
  internal spaces and size punctuation. Omission is `none`. Ordinary ANY has
  NUMERIC affinity while STRICT ANY uses identity (BLOB) affinity. The default precedes
  compact REAL conversion. Do not infer homogeneous storage from affinity or
  assume that STRICT or other constraints have been revalidated.
- **Comparisons.** The adapter compares integer keys only. Unspecified column
  collations are BINARY. Explicit names such as NOCASE are retained. A proof
  using non-key comparisons needs matching affinity conversions, text encoding,
  collation implementations and NULL semantics.
- **Observation.** Keep duplicate rows and ordered column labels. This reader
  scans in ascending signed rowid order and reverses for descending key order.
  Use bag equality for SQL without a promised order unless the theorem fixes
  the same scan. Keep errors distinct from empty answers. The boundary lemmas
  do not establish equivalence to a SQL compiler or arbitrary SQLite queries.

### Intended integration with read-only observations

The catalog and [observation foundation](https://github.com/hiloopai/silmaril-lean/pull/10184)
build independently. In a downstream module with both available, add
`import Silmaril.Semantics.SQLite.Relational.Observation.Thms` to the imports
for the examples above. For fixed cursor limits, pull a logical relation back
to admitted bytes and parsed SELECT frames as follows.

```lean
open Silmaril.SQLite.Relational (Ext)

def catalog? (bytes : Silmaril.Formats.Bytes) : Option LogicalCatalog :=
  (checkedCatalog bytes).toOption

def select? (frame : Frame) : Option Statement := do
  let stmt ← frame.parse.toOption
  match stmt with
  | .select .. => some stmt
  | _ => none

def observeReads {Inputs R : Type}
    (s : Ext LogicalCatalog (Statement × Inputs) R) :
    Ext (Ext.Admitted catalog?) (Ext.Admitted select? × Inputs) R :=
  Ext.reindex (Ext.parsed catalog?) (Prod.map (Ext.parsed select?) id) s
```

Both maps run from the new input to the logical one. `Ext.parse_parsed`
recovers each successful parse. Bindings and the entire result predicate
pass through unchanged. For an already resolved query use `id` as the query
map. The file map here requires complete catalog materialization, a stronger
condition than a successful named read. Keep the original `Except` diagnostics
for rejected inputs outside this admitted domain. Reindexing transports a
specification and leaves agreement with the executable SELECT to a separate
proof.

## Reproduce

On Linux x86-64 run `tests/formats/sqlite-immutable/run.sh` from the repository
root. The regression imports the repository's rowid cursor directly. The
catalog accepts a pure opener and step without importing the physical cursor.

The runner verifies the checked-in SQLite 3.54.1 hashes, creates fresh ordinary
databases, checks integrity, compares quoted headers and typed results, then
derives the CLI JSON fixture from the same pinned SQLite binary and checks three
statements through both argv and stdin for each encoding. It rechecks input
hashes. It covers UTF-8, UTF-16LE and UTF-16BE, schema gaps, automatic and
explicit indexes, sqlite_sequence, ALTER TABLE, signed rowids, mixed storage
classes, an interior tree and overflow. It also exercises query refusals,
transaction/control and edit refusal, sidecar refusal without new sidecars,
malformed alias slots, duplicate catalog entries and a late cursor failure after
an early key match. A second image per encoding checks complete materialization,
including an empty table, explicit NOCASE metadata, schema and VM lookups. The
mixed-schema image must refuse complete materialization. The spelling checks
cover omitted types, mixed case, multiword and sized types, INT versus INTEGER,
ordinary and STRICT ANY, and affinity precedence.
