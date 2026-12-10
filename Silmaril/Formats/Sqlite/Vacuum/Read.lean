module

public import Silmaril.Formats.Sqlite.Vacuum.Admission
public import Silmaril.Formats.Sqlite.File.Reader.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Reading and interpreting admitted VACUUM sources

This module interprets a source database for the executable VACUUM slice. It
admits ordinary table roots and rollback-mode freelist pages only when the file
accounts for every non-schema page exactly once. Malformed freelist ranges,
cycles, duplicate ownership and unaccounted pages fail closed.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

def readerError : File.Reader.Failure → Error
  | .invalidFreelist => .unsupported "invalid freelist ownership/accounting"
  | .duplicatePage _ => .unsupported "duplicate owned page in roots/freelist"
  | .unaccountedPages _ => .unsupported "every non-schema page must be either an admitted table root or a freelist page"
  | .schemaPageClaim => .unsupported "schema page cannot be claimed as a table or freelist page"
  | .reservedPageClaim page => .unsupported s!"reserved page {page} is claimed"
  | .pageOutOfBounds _ => .malformed
  | .pageLayout page => .unsupported s!"page {page} has malformed b-tree layout"
  | .pageKind page byte => .unsupported s!"page {page} has unsupported b-tree page kind {byte}"

def fromReader {α : Type} (value : Except File.Reader.Failure α) : Except Error α :=
  value.mapError readerError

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
  let header ← fromReader (File.Reader.readBtreeHeader image number)
  require (header.kind == .tableLeaf) (.unsupported s!"page {number} is not a table leaf")
  require (image.header.reserved == 0) (.unsupported "reserved page bytes are not admitted")
  let at_ := header.offset
  let count := header.cellCount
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
  discard <| fromReader (File.Reader.completeNonSchemaAccounting image roots)
  let pages ← roots.mapM (readTablePage image)
  pure ⟨image, headerPrefix, schemaRows, pages⟩

end Silmaril.Formats.Sqlite.Vacuum
