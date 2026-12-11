module

public import Silmaril.Formats.Sqlite.Vacuum.Admission
public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
public import Silmaril.Formats.Sqlite.Record.Defs

/-! # Reading and interpreting admitted VACUUM sources

This module interprets a source database for the executable VACUUM slice using
shared SQLite readers. Rowid-table contents are scanned through
`BTree.Rowid.Cursor`; global page accounting is checked through the shared
ownership classifier and the landed freelist scanner.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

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

def rowidErrorMessage : BTree.Rowid.Error → String
  | .formatVersion => "rowid table is not in rollback file format"
  | .pageReference page => s!"rowid table references invalid or duplicate page {page}"
  | .pageKind page => s!"page {page} is not an ordinary rowid-table page"
  | .layout page => s!"rowid table page {page} has unsupported or malformed layout"
  | .keyOrder page => s!"rowid table page {page} violates rowid order"
  | .depth page => s!"rowid table below page {page} exceeds admitted depth"
  | .overflow rowid => s!"row {rowid} uses an unsupported overflow chain"
  | .record rowid => s!"row {rowid} has an unsupported record payload"
  | .pageLimit => "rowid table scan exceeded the admitted page limit"
  | .payloadLimit => "rowid table payload exceeds the admitted scan limit"
  | .headerLimit => "record header exceeds the admitted limit"

def mapRowid {α : Type} : Except BTree.Rowid.Error α → Except Error α
  | .ok value => .ok value
  | .error error => .error (.unsupported (rowidErrorMessage error))

partial def scanRows (fuel : Nat) (cursor : BTree.Rowid.Cursor) : Except Error (List TableCell × BTree.Rowid.Cursor) := do
  match fuel with
  | 0 => throw (.unsupported "rowid table scan exceeded row budget")
  | fuel + 1 =>
      let (row?, next) ← mapRowid cursor.nextRawWithCursor
      match row? with
      | none => pure ([], next)
      | some row =>
          let values ← fromOption (.unsupported s!"row {row.rowid} has values outside UTF-8 record decoding")
            (row.record.values? .utf8)
          let (rest, done) ← scanRows fuel next
          let cell : TableCell := {
            rowid := row.rowid
            sourcePage := row.cellPage
            overflowPages := row.overflowPages
            payload := row.payload
            values := values.toList }
          pure (cell :: rest, done)

def readRowidTable (image : File.Image) (root : Nat) : Except Error Table := do
  let limits : BTree.Rowid.Limits := {
    maxPages := image.pageCount
    maxDepth := 20
    maxPayloadBytes := image.pageCount * image.header.usableSize
    maxHeaderBytes := image.pageCount * image.header.usableSize }
  let cursor ← mapRowid (BTree.Rowid.openCursor image root limits)
  let (cells, done) ← scanRows (image.pageCount * image.header.usableSize + 1) cursor
  require (sortedInt64Strict (cells.map TableCell.rowid)) (.unsupported s!"table rooted at {root} rowids are not strictly sorted")
  let overflowPages := cells.flatMap TableCell.overflowPages
  let treePages := done.claimedPages.filter fun page => !overflowPages.contains page
  pure ⟨root, treePages, cells⟩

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

def treeClaim (table : Table) : Integrity.Ownership.TreeClaim :=
  { root := table.sourceRoot, pages := table.sourcePages.erase table.sourceRoot }

def chainClaims (table : Table) : List Integrity.Ownership.ChainClaim :=
  table.cells.filterMap fun cell =>
    if cell.overflowPages.isEmpty then none else some ⟨cell.sourcePage, cell.overflowPages⟩

def requireOwned (image : File.Image) (freelist : File.Freelist) (schema tableTrees : List Table) : Except Error Unit := do
  let allTrees := schema ++ tableTrees
  let claims : Integrity.Ownership.Claims := {
    trees := allTrees.map treeClaim
    chains := allTrees.flatMap chainClaims
    freelist := Integrity.Ownership.FreelistClaim.ofFile freelist }
  match Integrity.Ownership.classify (Integrity.Ownership.Frame.ofImage image) claims with
  | .owned => pure ()
  | .invalid _ => throw (.unsupported "invalid page ownership/accounting")
  | .unsupported _ => throw (.unsupported "unsupported page ownership frame")

def decodeSupported (source : Bytes) : Except Error Supported := do
  let image ← fromOption Error.malformed (File.parse? source)
  noSideEffectsHeader image
  let headerPrefix ← firstPageHeader image
  let schemaTree ← readRowidTable image 1
  let schemaRows ← schemaTree.cells.mapM fun cell =>
    fromOption (.unsupported "sqlite_schema contains a row outside the admitted five-column table shape") (schemaRow? cell)
  let roots ← supportedRootPages schemaRows
  let freelist ← fromOption (.unsupported "invalid freelist ownership/accounting") (File.freelist? image)
  let tables ← roots.mapM (readRowidTable image)
  requireOwned image freelist [schemaTree] tables
  pure ⟨image, headerPrefix, schemaRows, schemaTree.sourcePages, tables⟩

end Silmaril.Formats.Sqlite.Vacuum
