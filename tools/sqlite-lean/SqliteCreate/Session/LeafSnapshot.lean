module

public import SqliteCreate.Session.Database
public import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs

/-! Pure conversion between a single native session and the STRICT packed
leaf profile. Only live slot-0 catalog bindings are part of the database.
The function-valued store has no enumeration of unrelated keys.

Encoding leaves the session and its monotone allocator unchanged. Schema
rowids and physical roots are dense in surviving creation order. Reopening
starts a new session with fresh logical IDs. Files do not record dropped IDs
or the old allocator. No file I/O or header counter advancement occurs here.

The catalog and each table must fit one packed 512-byte leaf. See
`Silmaril/Formats/Sqlite/File/LeafCatalog/README.md` for the image profile.
Run `tests/formats/sqlite-session-snapshot/run.sh` for the Lean and SQLite
round-trip checks. -/

public section
namespace SqliteSession

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite.Integrity (SchemaRow)
open Silmaril.Formats.Sqlite.BTree.Query (ReadModel)
open Silmaril.Formats.Sqlite.File
open Silmaril.SQLite.Relational (StrictType)

/-- Carry this alongside edits by replacing only `db` with the result of
`execute`. Imported SQL is indexed by the initial logical root minus two.
It preserves INT declarations and the legacy sample's unquoted spelling.
New tables use the codec's quoted DDL because the runtime retains no SQL. -/
structure LeafSnapshot where
  db : Database
  metadata : Write.Metadata := {}
  sourceSql : Array String := #[]

namespace LeafSnapshot

private def declaration (c : Column) : Except String LeafCatalog.Column := do
  let some type := StrictType.ofDeclaredType c.declared
    | throw s!"unsupported STRICT column type: {c.name}"
  return { name := c.name, type, rowidAlias := c.primary, notNull := c.notNull }

private def column (c : LeafCatalog.Column) : Column :=
  { name := c.name, declared := some (LeafCatalog.typeName c.type),
    primary := c.rowidAlias, notNull := c.notNull }

private def schema (s : LeafSnapshot) (t : Table) (physical : Nat) :
    Except String SchemaRow := do
  unless t.strict do throw s!"non-STRICT table: {t.name}"
  -- Use the session's admission rules too, including rowid shadowing.
  let _ ← execute {} (.create t.name t.columns true)
  let cols ← t.columns.mapM declaration
  let some row := LeafCatalog.schema? t.name physical cols
    | throw s!"unsupported schema: {t.name}"
  let some sql := s.sourceSql[t.root - 2]? | do
    -- INT is an imported spelling only in the packed session profile.
    if cols.any (·.type == .int) then throw "use INTEGER for new packed tables"
    return row
  let original := { row with sql }
  let some imported := LeafCatalog.columns? original
    | throw s!"unsupported imported schema: {t.name}"
  unless imported == cols do
    throw s!"imported schema disagrees with session: {t.name}"
  return original

/-- Emit fresh bytes only after the codec reopens and compares the complete
snapshot. Pass ordered logical entries through unchanged. The codec checks
signed rowid range, order, width, strict storage classes and alias equality
before writing a NULL disk slot for INTEGER PRIMARY KEY. -/
def encode (s : LeafSnapshot) : Except String Bytes := do
  let db := s.db
  unless db.nextRoot ≥ 2 + s.sourceSql.size do throw "invalid session allocator"
  let mut previous := 1
  let mut tables := #[]
  for t in db.tables.reverse do
    unless previous < t.root && t.root < db.nextRoot do
      throw s!"invalid logical root or catalog order: {t.root}"
    previous := t.root
    let some id := db.catalog.resolve 0 t.root | throw s!"unresolved root: {t.root}"
    let some rows := db.store id | throw s!"missing table in store: {t.name}"
    let row ← schema s t (tables.size + 2)
    tables := tables.push (row, ReadModel.ofList rows)
  (LeafCatalog.encode { tables := tables.toList, metadata := s.metadata }).mapError reprStr

/-- Rebuild the catalog with the runtime's CREATE checks. Install the
validated entries directly so hidden rowids, compact REALs decoded as REAL
and all five ANY storage classes survive without another INSERT or affinity
conversion. A failure returns no partial session. -/
def decode (bytes : Bytes) : Except String LeafSnapshot := do
  let image ← (LeafCatalog.decode bytes).mapError reprStr
  let mut db : Database := {}
  let mut sourceSql := #[]
  for (row, table) in image.tables do
    let some cols := LeafCatalog.columns? row | throw s!"unsupported schema: {row.name}"
    let (next, _) ← execute db (.create row.name (cols.map column) true)
    let some id := next.catalog.resolve 0 row.rootPage | throw s!"unresolved root: {row.rootPage}"
    db := { next with store := next.store.set id table.entries }
    sourceSql := sourceSql.push row.sql
  return { db, metadata := image.metadata, sourceSql }

end LeafSnapshot
end SqliteSession
