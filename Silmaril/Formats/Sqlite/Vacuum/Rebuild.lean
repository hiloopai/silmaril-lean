module

public import Silmaril.Formats.Sqlite.Vacuum.Read
public import Silmaril.Formats.Sqlite.BTree.Index.Write.Defs
public import Silmaril.Formats.Sqlite.Record.Write.Defs

/-! # Pure VACUUM rebuild plan

Given an admitted source interpretation, this module constructs compact bytes:
it drops admitted freelist pages, remaps table roots, and re-encodes rowid-table
b-trees. The writer builds balanced interior levels and uses the
shared payload split rule for table and catalog overflow.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

def writerError : BTree.Rowid.Write.Error → Error
  | .overflowPayload => .unsupported "rowid cell payload could not be laid out in this VACUUM slice"
  | .pageFull page => .pageFull page
  | .emptyInterior => .unsupported "empty interior rowid table output is not admitted"
  | .tooManyLeaves => .unsupported "writer depth limit exceeded"

def mapWriter {α : Type} : Except BTree.Rowid.Write.Error α → Except Error α
  | .ok value => .ok value
  | .error error => .error (writerError error)

/-- Replace only the root integer. Copy the serial types and encoded
column bodies of the other fields without transcoding the DDL. -/
def remapRoot? (row : SchemaRow) (root : Nat) : Option Bytes := do
  let record ← Record.parse? (File.View.ofBytes row.payload)
  guard (record.columns.size == 5)
  let code := Record.Write.integerCode (Int64.ofInt root)
  let columns := record.columns.toList.zipIdx
  let serials := columns.flatMap fun (col, i) =>
    (Varint.encode (UInt64.ofNat (if i == 3 then code else col.code))).toList
  let body := columns.flatMap fun (col, i) =>
    if i == 3 then be (Record.serialType code).width root else col.payload.materialize.toList
  let size := Record.Write.headerSize serials.length
  pure (Bytes.ofList ((Varint.encode (UInt64.ofNat size)).toList ++ serials ++ body))

def planTree (pageSize root : Nat) (tree : Tree) : Except Error BTree.Rowid.Write.Plan :=
  match tree.contents with
  | .table rows =>
      let cells := rows.map fun (key, payload) => { key, payload }
      mapWriter (BTree.Rowid.Write.encode pageSize root (root + 1) [] cells)
  | .index records => mapWriter (BTree.Index.Write.encode pageSize root records)

def normalizedHeader (db : Supported) (pageCount : Nat) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 28 4 pageCount header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 40 4 (db.image.header.schemaCookie + 1) header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

/-- Require a dense page plan, including page one, before materializing.
Sorting once avoids repeated linear lookups in large plans. -/
def materializePages (pageCount : Nat) (pages : List BTree.Rowid.Write.Page) : Except Error Bytes := do
  let ordered := pages.mergeSort fun a b => a.number ≤ b.number
  require (ordered.map (·.number) == List.range' 1 pageCount) .verification
  let mut data := ByteArray.empty
  for page in ordered do
    data := data ++ (Bytes.ofList page.bytes).data
  pure ⟨data⟩

def encodeSupported (db : Supported) : Except Error Bytes := do
  let pageSize := db.image.header.pageSize
  let mut next := 2
  let mut pages := []
  let mut catalog : List BTree.Rowid.Write.Cell := []
  for obj in db.objects do
    let row := obj.schema
    match obj.tree? with
    | none => catalog := ⟨row.rowid, row.payload⟩ :: catalog
    | some tree =>
        let plan ← planTree pageSize next tree
        let payload ← fromOption .verification (remapRoot? row plan.root)
        catalog := ⟨row.rowid, payload⟩ :: catalog
        pages := plan.pages ++ pages
        next := plan.next
  let schema ← mapWriter (BTree.Rowid.Write.encode pageSize 1 next (List.replicate 100 0) catalog.reverse)
  let count := schema.next - 1
  let schemaPages := schema.pages.map fun p =>
    if p.number == 1 then { p with bytes := normalizedHeader db count ++ p.bytes.drop 100 } else p
  materializePages count (schemaPages ++ pages)

end Silmaril.Formats.Sqlite.Vacuum
