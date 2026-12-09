module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
public import Silmaril.Formats.Sqlite.Record.Write.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Native SQLite VACUUM slice

This module implements a deliberately small, executable `VACUUM INTO` core. It
is not a general SQLite engine. It accepts a clean main-database snapshot whose
schema and every user table fit in single table-leaf b-trees without overflow.
Rollback-mode freelist trunks and leaves are admitted only when their accounting
covers every non-root page; the rebuild drops them and remaps roots densely.
Auto-vacuum pointer maps, WAL, indices, triggers, views or WITHOUT ROWID tables
are refused. The rebuild repacks the admitted table leaves and verifies
that the decoded logical observation at this boundary is unchanged before it
returns bytes to the CLI.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

inductive Error where
  | malformed
  | unsupported (reason : String)
  | pageFull (page : Nat)
  | verification
  deriving DecidableEq, Repr

structure SchemaRow where
  rowid : Int64
  type : String
  name : String
  tableName : String
  rootPage : Nat
  sql : String
  payload : Bytes
  deriving DecidableEq

structure TableCell where
  rowid : Int64
  payload : Bytes
  values : List Value
  deriving DecidableEq

structure TablePage where
  number : Nat
  cells : List TableCell
  deriving DecidableEq

structure Supported where
  image : File.Image
  headerPrefix : Bytes
  schemaRows : List SchemaRow
  pages : List TablePage

structure TableObservation where
  rootPage : Nat
  rows : List (Int64 × List Value)
  deriving DecidableEq

structure Observation where
  schema : List (Int64 × String × String × String × Nat × String)
  tables : List TableObservation
  deriving DecidableEq

structure Result where
  bytes : Bytes
  sourceObservation : Observation
  outputObservation : Observation
  verified : outputObservation = sourceObservation

namespace Error

def message : Error → String
  | .malformed => "malformed or unsupported SQLite database image"
  | .unsupported reason => s!"unsupported SQLite VACUUM slice: {reason}"
  | .pageFull page => s!"rebuilt page {page} does not fit"
  | .verification => "internal verification failed: rebuilt image changed the supported observation"

end Error

def be (width value : Nat) : List UInt8 :=
  (List.range width).map fun index => UInt8.ofNat (value / 256 ^ (width - 1 - index))

def writeAt (offset width value : Nat) (bytes : List UInt8) : List UInt8 :=
  bytes.take offset ++ be width value ++ bytes.drop (offset + width)

def fromOption {α : Type} (error : Error) : Option α → Except Error α
  | some value => .ok value
  | none => .error error

def viewList? (view : File.View) : Option (List UInt8) :=
  (List.range view.length).mapM view.get?

def require (condition : Bool) (error : Error) : Except Error Unit :=
  if condition then .ok () else .error error

def firstPageHeader (image : File.Image) : Except Error Bytes := do
  let page ← fromOption Error.malformed (image.page? 1)
  let headerView ← fromOption Error.malformed (page.sub? 0 100)
  pure headerView.materialize

def sortedInt64StrictAux (previous : Int64) : List Int64 → Bool
  | [] => true
  | current :: rest => decide (previous.toInt < current.toInt) && sortedInt64StrictAux current rest

def sortedInt64Strict : List Int64 → Bool
  | [] => true
  | first :: rest => sortedInt64StrictAux first rest

def intervalsDisjointAux (previousStop : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (start, stop) :: rest => decide (previousStop ≤ start) && intervalsDisjointAux stop rest

def intervalsDisjoint : List (Nat × Nat) → Bool
  | [] => true
  | (_, stop) :: rest => intervalsDisjointAux stop rest

def decodeTableCell? (page : File.View) (usableSize offset : Nat) : Option TableCell := do
  let usable ← page.sub? 0 usableSize
  let (length, keyAt) ← Varint.readNat? usable offset
  let (key, payloadAt) ← Varint.readNat? usable keyAt
  if length > usableSize - 35 then none else do
    let payloadView ← usable.sub? payloadAt length
    let payload := payloadView.materialize
    let values ← Record.decode? .utf8 payload
    pure ⟨Int64.ofInt (File.signed 8 key), payload, values.toList⟩

def tableCellStop? (page : File.View) (usableSize offset : Nat) : Option Nat := do
  let usable ← page.sub? 0 usableSize
  let (length, keyAt) ← Varint.readNat? usable offset
  let (_, payloadAt) ← Varint.readNat? usable keyAt
  if length > usableSize - 35 then none else do
    let stop := max (payloadAt + length) (offset + 4)
    if stop ≤ usableSize then some stop else none

def readTablePage (image : File.Image) (number : Nat) : Except Error TablePage := do
  let page ← fromOption Error.malformed (image.page? number)
  let at_ := if number = 1 then 100 else 0
  require (page.get? at_ == some 13) (.unsupported s!"page {number} is not a table leaf")
  require (image.header.reserved == 0) (.unsupported "reserved page bytes are not admitted")
  let count ← fromOption Error.malformed (page.be? (at_ + 3) 2)
  require (at_ + 8 + 2 * count ≤ image.header.usableSize) (.unsupported s!"page {number} pointer array exceeds usable bytes")
  let offsets ← (List.range count).mapM fun i =>
    fromOption Error.malformed (page.be? (at_ + 8 + 2 * i) 2)
  let cells ← offsets.mapM fun offset =>
    match decodeTableCell? page image.header.usableSize offset with
    | some cell => pure cell
    | none => throw (.unsupported s!"page {number} has an overflow, malformed, or undecodable table cell")
  let stops ← offsets.mapM fun offset =>
    fromOption (.unsupported s!"page {number} has a malformed table cell extent") (tableCellStop? page image.header.usableSize offset)
  let spans := (offsets.zip stops).mergeSort fun a b => decide (a.1 ≤ b.1)
  require (intervalsDisjoint spans) (.unsupported s!"page {number} has overlapping cells")
  require (spans.all fun span => decide (at_ + 8 + 2 * count ≤ span.1)) (.unsupported s!"page {number} has a cell overlapping the page header")
  require (sortedInt64Strict (cells.map TableCell.rowid)) (.unsupported s!"page {number} rowids are not strictly sorted")
  pure ⟨number, cells⟩

def schemaRow? (cell : TableCell) : Option SchemaRow :=
  match cell.values with
  | [.text type, .text name, .text tableName, .integer root, .text sql] =>
      if 0 ≤ root.toInt then some ⟨cell.rowid, type, name, tableName, root.toInt.toNat, sql, cell.payload⟩ else none
  | _ => none

def supportedRootPages (rows : List SchemaRow) : Except Error (List Nat) := do
  rows.mapM fun row => do
    require (row.type = "table") (.unsupported s!"schema object {row.name} is a {row.type}; only ordinary tables are admitted")
    require (!row.name.startsWith "sqlite_") (.unsupported s!"system table {row.name} is not admitted")
    require (row.rootPage ≥ 2) (.unsupported s!"schema object {row.name} has no admitted root page")
    require (!row.sql.contains "WITHOUT ROWID") (.unsupported s!"table {row.name} is WITHOUT ROWID or contains an unsupported marker")
    require (!row.sql.contains "VIRTUAL") (.unsupported s!"virtual table {row.name} is not admitted")
    pure row.rootPage

def disjoint (left right : List Nat) : Bool :=
  left.all fun value => !right.contains value

def compactRoot (index : Nat) : Nat := index + 2

def noSideEffectsHeader (image : File.Image) : Except Error Unit := do
  require (image.header.writeVersion == 1 && image.header.readVersion == 1)
    (.unsupported "WAL-mode or non-rollback journal headers are refused")
  require (image.header.reserved == 0) (.unsupported "reserved page bytes are refused")
  require (!image.header.autoVacuum) (.unsupported "auto_vacuum pointer-map databases are refused")
  require (image.header.encoding == .utf8) (.unsupported "only UTF-8 text encoding is admitted")
  require (image.header.schemaFormat == 4) (.unsupported "only schema format 4 is admitted")
  require (image.pageCount == image.physicalPageCount) (.unsupported "trailing physical pages are refused")

def decodeSupported (source : Bytes) : Except Error Supported := do
  let image ← fromOption Error.malformed (File.parse? source)
  noSideEffectsHeader image
  let headerPrefix ← firstPageHeader image
  let schemaPage ← readTablePage image 1
  let schemaRows ← schemaPage.cells.mapM fun cell =>
    fromOption (.unsupported "sqlite_schema contains a row outside the admitted five-column table shape") (schemaRow? cell)
  let roots ← supportedRootPages schemaRows
  let freelist ← fromOption (.unsupported "invalid freelist ownership/accounting") (File.freelist? image)
  let freePages := freelist.trunks ++ freelist.leaves
  require (decide roots.Nodup) (.unsupported "duplicate table root pages are refused")
  require (disjoint roots freePages) (.unsupported "table root page is also on the freelist")
  let owned := roots ++ freePages
  require (decide owned.Nodup) (.unsupported "duplicate owned page in roots/freelist")
  require (owned.length == image.pageCount - 1)
    (.unsupported "every non-schema page must be either an admitted table root or a freelist page")
  let pages ← roots.mapM (readTablePage image)
  pure ⟨image, headerPrefix, schemaRows, pages⟩

def Supported.observation (db : Supported) : Observation :=
  { schema := (db.schemaRows.zipIdx.map fun (row, index) =>
      (row.rowid, row.type, row.name, row.tableName, compactRoot index, row.sql))
    tables := (db.pages.zipIdx.map fun (page, index) =>
      { rootPage := compactRoot index
        rows := page.cells.map fun cell => (cell.rowid, cell.values) }) }

def tableCellBytes (cell : TableCell) : List UInt8 :=
  let data := (Varint.encode (UInt64.ofNat cell.payload.length)).toList ++
    (Varint.encode cell.rowid.toUInt64).toList ++ cell.payload.toList
  data ++ List.replicate (4 - data.length) 0

def layoutTablePage (pageSize number : Nat) (leading : List UInt8) (cells : List TableCell) : Except Error (List UInt8) := do
  let cellBytes := cells.map tableCellBytes
  let contents := cellBytes.flatten
  let start := pageSize - contents.length
  let used := leading.length + 8 + 2 * cells.length
  if used + contents.length ≤ pageSize then
    let offsets := cellBytes.foldl (fun (acc : List Nat × Nat) cell => (acc.1 ++ [acc.2], acc.2 + cell.length)) ([], start) |>.1
    pure (leading ++ [13, 0, 0] ++ be 2 cells.length ++ be 2 (if pageSize = 65536 ∧ start = 65536 then 0 else start) ++ [0] ++
      offsets.flatMap (be 2) ++ List.replicate (start - used) 0 ++ contents)
  else
    throw (.pageFull number)

def compactSchemaCell (row : SchemaRow) (rootPage : Nat) : Except Error TableCell := do
  let payload ← fromOption (.unsupported s!"schema row too large after root remap: {row.name}")
    (Record.Write.local? [.text row.type, .text row.name, .text row.tableName,
      .integer (Int64.ofInt rootPage), .text row.sql])
  pure { rowid := row.rowid, payload := Bytes.ofList payload, values := [] }

def normalizedHeader (db : Supported) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 28 4 (db.pages.length + 1) header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

def encodeSupported (db : Supported) : Except Error Bytes := do
  let schemaCells ← db.schemaRows.zipIdx.mapM fun (row, index) => compactSchemaCell row (compactRoot index)
  let schema ← layoutTablePage db.image.header.pageSize 1 (normalizedHeader db) schemaCells
  let pages ← db.pages.zipIdx.mapM fun (page, index) => layoutTablePage db.image.header.pageSize (compactRoot index) [] page.cells
  pure (Bytes.ofList (schema ++ pages.flatten))

def compactInto (source : Bytes) : Except Error Result := do
  let input ← decodeSupported source
  let outputBytes ← encodeSupported input
  let output ← decodeSupported outputBytes
  if h : output.observation = input.observation then
    pure ⟨outputBytes, input.observation, output.observation, h⟩
  else
    throw .verification

end Silmaril.Formats.Sqlite.Vacuum
