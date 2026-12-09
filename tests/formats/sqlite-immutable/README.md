# Immutable SQLite session reads

Import [SqliteSession.ImmutableSnapshot](../../../tools/sqlite-lean/SqliteSession/ImmutableSnapshot.lean).
The adapter takes one clean, initialized main database image and a pure scan.
The caller must establish a stable snapshot and exclude WAL and hot journals.
The adapter has no file operations, session edits or publication path.

With the [rowid cursor](https://github.com/hiloopai/silmaril-lean/pull/10177)
in scope, the complete binding is

```lean
open SqliteSession
open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Rowid

def readSnapshot (bytes : Silmaril.Formats.Bytes) (limits : Limits) :
    Except String ImmutableSnapshot := do
  let some image := File.parse? bytes | throw "invalid SQLite image"
  ImmutableSnapshot.open (.ofCursor image (fun img root => openCursor img root limits) Cursor.next)

def runSelect (snapshot : ImmutableSnapshot) (stmt : Statement) : Except String Result :=
  snapshot.query stmt
```

Opening consumes root 1. Query `sqlite_schema` or `sqlite_master` for the five
original fields, including NULL SQL for automatic indexes. Explicitly project
`rowid` to see the original schema keys. Opening checks record shape, ordering,
names and root bounds. It does not validate all schema SQL, tree ownership or
the rest of the file.

A table SELECT binds the complete stored CREATE before scanning its root.
The [session SELECT grammar](../../../docs/projects/sqlite-shell.md#accepted-sql)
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

## Reproduce

On Linux x86-64 run `tests/formats/sqlite-immutable/run.sh` from the repository
root. The regression compiles the cursor at
[`7030467cd6`](https://github.com/hiloopai/silmaril-lean/commit/7030467cd65fc548570c8766da58145e529cdee4)
as a scratch module. A shallow checkout needs fetch access to that commit on
`origin`. The production adapter has no dependency on this separate branch.

The runner verifies the checked-in SQLite 3.54.1 hashes, creates fresh ordinary
databases, checks integrity, compares quoted headers and typed results, and
rechecks input hashes. It covers UTF-8, UTF-16LE and UTF-16BE, schema gaps,
automatic and explicit indexes, sqlite_sequence, ALTER TABLE, signed rowids,
mixed storage classes, an interior tree and overflow. It also exercises query
refusals, malformed alias slots, duplicate catalog entries and a late cursor
failure after an early key match.
