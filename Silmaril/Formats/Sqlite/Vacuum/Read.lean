module

public import Silmaril.Formats.Sqlite.Vacuum.Admission
public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
public import Silmaril.Formats.Sqlite.Integrity.Freelist.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
public import Silmaril.Formats.Sqlite.File.Write.Defs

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
        return ⟨.table rows.reverse, ⟨root, pages⟩, chains.reverse⟩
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

/-- Keep every index entry, including the records stored on interior
pages. The sequence comes from the shared assembly, never a byte sort. -/
def readIndex (image : File.Image) (root : Nat) : Except Error Tree := do
  let tree ← match BTree.Wire.Tree.assembleImage image root with
    | .ok tree => pure tree
    | .error (.limit why) => throw (.unsupported s!"index reader limit: {reprStr why}")
    | .error (.structural _) => throw .malformed
  require (tree.family == .index) .malformed
  let mut count := 0
  for p in tree.tree.pagesEvidence do
    let page ← fromOption .malformed (image.usablePage? p.number)
    let h := p.header
    require ((h.pointerArraySpan p.number).stop ≤ h.contentStart && h.contentStart ≤ page.length) .malformed
    require (h.cellCount != 0 || (p.number == root && !p.kind.isInterior)) .malformed
    let spans := p.cells.toArray.map fun c => { start := c.span.start, stop := c.span.stop }
    require (BTree.Rowid.checkSpace page h.contentStart h.firstFreeblock h.fragmented spans) .malformed
    count := count + h.cellCount
  let records ← tree.entries.mapM fun entry => do
    let .indexRecord bytes := entry | throw .malformed
    let payload := Bytes.ofList bytes
    require (Record.parse? (File.View.ofBytes payload)).isSome .malformed
    pure payload
  require (count == records.length) .malformed
  pure ⟨.index records, tree.treeClaim, tree.overflowClaims⟩

def readObject (image : File.Image) (row : SchemaRow) : Except Error Object := do
  -- A virtual table declaration has root zero. Its on-disk shadow
  -- objects, if any, are separate ordinary catalog entries.
  if row.type == "view" || row.type == "trigger" || (row.type == "table" && row.rootPage == 0) then
    require (row.rootPage == 0 && row.sql.isSome) .malformed
    return ⟨row, none⟩
  require (row.rootPage ≥ 2 && (row.type == "index" || (row.type == "table" && row.sql.isSome)))
    (.unsupported s!"unsupported catalog object {row.name}")
  let page ← fromOption .malformed (image.page? row.rootPage)
  let tag ← fromOption .malformed (page.get? 0)
  let kind ← fromOption .malformed (BTree.Wire.PageKind.ofTypeByte? tag.toNat)
  let tree ← match kind.treeKind with
    | .table =>
        require (row.type == "table") .malformed
        readRowidTable image row.rootPage
    | .index => readIndex image row.rootPage
  pure ⟨row, some tree⟩

def noSideEffectsHeader (image : File.Image) : Except Error Unit := do
  require (image.header.writeVersion == 1 && image.header.readVersion == 1)
    (.unsupported "WAL-mode or non-rollback journal headers are refused")
  if image.header.reserved != 0 then
    for n in [1:image.pageCount+1] do
      let page ← fromOption .malformed (image.page? n)
      let tail ← fromOption .malformed (page.sub? image.header.usableSize image.header.reserved)
      require (tail.materialize.toList.all (· == 0))
        (.unsupported "nonzero reserved tail requires a codec-specific policy")
  require (!image.header.autoVacuum) (.unsupported "auto_vacuum pointer-map databases are refused")
  require (image.header.schemaFormat == 4 || image.header.schemaFormat == 0)
    (.unsupported "legacy schema format is not admitted")
  require (image.pageCount == image.physicalPageCount) (.unsupported "trailing physical pages are refused")

def requireOwned (image : File.Image) (trees : List Tree) : Except Error Unit := do
  match Integrity.Freelist.checkImage image (trees.map Tree.claim) (trees.flatMap Tree.chains) with
  | .valid => pure ()
  | .refused why => throw (.unsupported s!"invalid freelist ownership/accounting: {reprStr why}")
  | .corrupt diagnostics => throw (.invalidOwnership diagnostics)
  | .unsupported gap => throw (.unsupported s!"unsupported page ownership frame: {reprStr gap}")

/-- SQLite opens a zero-byte file as an empty database. Model its initial
state with the pinned default page size and an uninitialized catalog. -/
def emptySource : Bytes :=
  let header := File.Write.headerFor 1 { schemaCookie := 0, sqliteVersion := 3054001 }
  let header := writeAt 16 2 4096 (writeAt 44 4 0 (writeAt 56 4 0 header))
  Bytes.ofList (header ++ [13, 0, 0, 0, 0, 16, 0, 0] ++ List.replicate (4096 - 108) 0)

def decodeSupported (source : Bytes) : Except Error Supported := do
  let image ← fromOption Error.malformed (File.parse? (if source.length == 0 then emptySource else source))
  noSideEffectsHeader image
  let headerPrefix ← firstPageHeader image
  let catalog ← readRowidTable image 1
  let .table rows := catalog.contents | throw .malformed
  require (image.header.schemaFormat != 0 || rows.isEmpty) .malformed
  let objects ← rows.mapM fun cell => do
    let row ← fromOption (.unsupported "unreadable catalog row") (schemaRow? image.header.encoding cell)
    readObject image row
  requireOwned image (catalog :: objects.filterMap Object.tree?)
  pure ⟨image, headerPrefix, objects⟩

end Silmaril.Formats.Sqlite.Vacuum
