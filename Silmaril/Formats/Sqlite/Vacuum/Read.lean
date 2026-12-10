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

/-- The shared cursor checks signed separator bounds and leaf depth.
Keep the final cursor to account for every claimed page. -/
def readRowidTable (image : File.Image) (root : Nat) : Except Error Tree := do
  let budget := image.pageCount * image.header.usableSize
  let limits : BTree.Rowid.Limits := {
    maxPages := image.pageCount, maxDepth := 20
    maxPayloadBytes := budget, maxHeaderBytes := budget }
  let mut cursor ← mapRowid (BTree.Rowid.openCursor image root limits)
  let mut rows := []
  let mut chains : List Integrity.Ownership.ChainClaim := []
  let mut spill : Std.TreeSet Nat := ∅
  for _ in [:budget+1] do
    let (row?, next) ← mapRowid cursor.nextRawWithCursor
    cursor := next
    match row? with
    | none =>
        let pages := cursor.claimedPages.filter fun n => n != root && !spill.contains n
        return ⟨rows.reverse, ⟨root, pages⟩, chains.reverse⟩
    | some row =>
        rows := (row.rowid, row.payload) :: rows
        unless row.overflowPages.isEmpty do
          chains := ⟨row.cellPage, row.overflowPages⟩ :: chains
          for n in row.overflowPages do spill := spill.insert n
  throw (.unsupported "rowid scan exceeded row budget")

def schemaRow? (encoding : File.TextEncoding) (cell : Int64 × Bytes) : Option SchemaRow := do
  let values ← Record.decode? encoding cell.2
  let [.text kind, .text name, .text tableName, .integer root, ddl] := values.toList | none
  guard (root.toInt ≥ 0)
  let sql ← match ddl with
    | .text s => some (some s)
    | .null => some none
    | _ => none
  pure ⟨cell.1, kind, name, tableName, root.toInt.toNat, sql, cell.2⟩

def readObject (image : File.Image) (row : SchemaRow) : Except Error Object := do
  if row.type == "view" || row.type == "trigger" then
    require (row.rootPage == 0 && row.sql.isSome) .malformed
    return ⟨row, none⟩
  require (row.type == "table" && row.rootPage ≥ 2 && row.sql.isSome)
    (.unsupported s!"unsupported catalog object {row.name}")
  let tree ← readRowidTable image row.rootPage
  pure ⟨row, some tree⟩

def noSideEffectsHeader (image : File.Image) : Except Error Unit := do
  require (image.header.writeVersion == 1 && image.header.readVersion == 1)
    (.unsupported "WAL-mode or non-rollback journal headers are refused")
  require (image.header.reserved == 0) (.unsupported "reserved page bytes are refused")
  require (!image.header.autoVacuum) (.unsupported "auto_vacuum pointer-map databases are refused")
  require (image.header.schemaFormat == 4) (.unsupported "only schema format 4 is admitted")
  require (image.pageCount == image.physicalPageCount) (.unsupported "trailing physical pages are refused")

def requireOwned (image : File.Image) (trees : List Tree) : Except Error Unit := do
  let freelist ← fromOption (.unsupported "invalid freelist ownership/accounting") (File.freelist? image)
  let claims : Integrity.Ownership.Claims := {
    trees := trees.map Tree.claim, chains := trees.flatMap Tree.chains
    freelist := Integrity.Ownership.FreelistClaim.ofFile freelist }
  match Integrity.Ownership.classify (Integrity.Ownership.Frame.ofImage image) claims with
  | .owned => pure ()
  | .invalid _ => throw .malformed
  | .unsupported _ => throw (.unsupported "unsupported page ownership frame")

def decodeSupported (source : Bytes) : Except Error Supported := do
  let image ← fromOption Error.malformed (File.parse? source)
  noSideEffectsHeader image
  let headerPrefix ← firstPageHeader image
  let catalog ← readRowidTable image 1
  let objects ← catalog.rows.mapM fun cell => do
    let row ← fromOption (.unsupported "unreadable catalog row") (schemaRow? image.header.encoding cell)
    readObject image row
  requireOwned image (catalog :: objects.filterMap Object.tree?)
  pure ⟨image, headerPrefix, objects⟩

end Silmaril.Formats.Sqlite.Vacuum
