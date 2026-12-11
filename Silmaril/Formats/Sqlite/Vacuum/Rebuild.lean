module

public import Silmaril.Formats.Sqlite.Vacuum.Read
public import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Defs
public import Silmaril.Formats.Sqlite.Record.Write.Defs

/-! # Pure VACUUM rebuild plan

Given an admitted source interpretation, this module constructs compact bytes:
it drops admitted freelist pages, remaps table roots, and re-encodes rowid-table
b-trees. The writer supports one leaf or one table-interior root over multiple
leaf pages, with overflow chains encoded by the shared SQLite split rules;
deeper output trees remain an explicit gap.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats
structure PlannedTable where
  table : Table
  root : Nat
  plan : BTree.Rowid.Write.Plan

def writerError : BTree.Rowid.Write.Error → Error
  | .overflowPayload => .unsupported "rowid cell payload could not be laid out in this VACUUM slice"
  | .pageFull page => .pageFull page
  | .emptyInterior => .unsupported "empty interior rowid table output is not admitted"
  | .tooManyLeaves => .unsupported "rowid table output needs a deeper interior tree than this slice writes"

def mapWriter {α : Type} : Except BTree.Rowid.Write.Error α → Except Error α
  | .ok value => .ok value
  | .error error => .error (writerError error)

def tableCellBytes (cell : TableCell) : BTree.Rowid.Write.Cell :=
  { key := cell.rowid, payload := cell.payload }

def planTables (pageSize next : Nat) : List Table → Except Error (List PlannedTable × Nat)
  | [] => pure ([], next)
  | table :: rest => do
      let plan ← mapWriter (BTree.Rowid.Write.encode pageSize next (next + 1) [] (table.cells.map tableCellBytes))
      let (planned, next) ← planTables pageSize plan.next rest
      pure ({ table, root := plan.root, plan } :: planned, next)

def compactSchemaCell (pageSize : Nat) (row : SchemaRow) (rootPage : Nat) : Except Error BTree.Rowid.Write.Cell := do
  let payload ← fromOption (.unsupported s!"schema row too large after root remap: {row.name}")
    (Record.Write.localWithLimit? (pageSize - 35) [.text row.type, .text row.name, .text row.tableName,
      .integer (Int64.ofInt rootPage), .text row.sql])
  pure { key := row.rowid, payload := Bytes.ofList payload }

def normalizedHeader (db : Supported) (pageCount : Nat) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 28 4 pageCount header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 40 4 (db.image.header.schemaCookie + 1) header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

def plannedTables (db : Supported) : Except Error (List PlannedTable × Nat) :=
  planTables db.image.header.pageSize 2 db.tables

def Supported.observation (db : Supported) : Except Error Observation := do
  let (tables, _) ← plannedTables db
  pure {
    schema := (db.schemaRows.zip tables).map fun (row, table) =>
      (row.rowid, row.type, row.name, row.tableName, table.root, row.sql)
    tables := tables.map fun table =>
      { rootPage := table.root
        rows := table.table.cells.map fun cell => (cell.rowid, cell.values) } }

def findPage? (pages : List BTree.Rowid.Write.Page) (number : Nat) : Option (List UInt8) :=
  match pages.find? (fun page => page.number == number) with
  | some page => some page.bytes
  | none => none

def materializePages (pageCount : Nat) (pages : List BTree.Rowid.Write.Page) : Except Error Bytes := do
  let bytes ← (List.range' 1 pageCount).mapM fun number =>
    fromOption (.unsupported s!"internal rebuild plan did not produce page {number}") (findPage? pages number)
  pure (Bytes.ofList bytes.flatten)

def encodeSupported (db : Supported) : Except Error Bytes := do
  let pageSize := db.image.header.pageSize
  let (tables, afterTables) ← plannedTables db
  let schemaCells ← (db.schemaRows.zip tables).mapM fun (row, table) => compactSchemaCell pageSize row table.root
  /- First plan with a same-length placeholder header to discover whether the
     sqlite_schema tree needs child pages after the table plans. -/
  let schemaProbe ← mapWriter (BTree.Rowid.Write.encode pageSize 1 afterTables (List.replicate 100 0) schemaCells)
  let pageCount := schemaProbe.next - 1
  let schema ← mapWriter (BTree.Rowid.Write.encode pageSize 1 afterTables (normalizedHeader db pageCount) schemaCells)
  materializePages pageCount (schema.pages ++ (tables.flatMap fun table => table.plan.pages))

end Silmaril.Formats.Sqlite.Vacuum
