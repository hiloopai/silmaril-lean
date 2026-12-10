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

/-- Map a dense allocation ordinal to an ordinary page. Each map serves
usableSize / 5 slots. The lock page costs one slot even when SQLite
moves a coincident pointer map to the following page. -/
def pageAddress (h : File.Header) (ordinal : Nat) : Nat :=
  let slot := fun n =>
    if h.autoVacuum && n ≥ 2 then n + 1 + (n - 2) / (h.usableSize / 5) else n
  let page := slot ordinal
  if page < h.lockPage then page else slot (ordinal + 1)

def planTree (pageSize root childStart : Nat) (tree : Tree)
    (address : Nat → Nat) : Except Error BTree.Rowid.Write.Plan :=
  match tree.contents with
  | .table rows =>
      let cells := rows.map fun (key, payload) => { key, payload }
      mapWriter (BTree.Rowid.Write.encode pageSize root childStart [] cells address)
  | .index records => mapWriter (BTree.Index.Write.encode pageSize root records childStart address)

structure Options where
  pageSize? : Option Nat := none
  reserve? : Option Nat := none

/-- The pinned sqlite3BtreeSetPageSize raises 512 to 1024 when
the requested reserve would leave fewer than 480 usable bytes. -/
def adjustedSize (size reserve : Nat) : Nat :=
  if size == 512 && reserve > 32 then 1024 else size

def Options.geometry (opt : Options) (source : File.Header) : Except Error (Nat × Nat) := do
  let size := opt.pageSize?.getD source.pageSize
  let reserve := opt.reserve?.getD source.reserved
  require (File.validPageSize size && reserve ≤ 255) (.unsupported "invalid requested page geometry")
  pure (adjustedSize size reserve, reserve)

def normalizedHeader (db : Supported) (pageCount size reserve : Nat) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 16 2 (if size == 65536 then 1 else size) header
  let header := writeAt 20 1 reserve header
  let header := writeAt 28 4 pageCount header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 40 4 (db.image.header.schemaCookie + 1) header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

/-- Require a dense page plan, including page one, before materializing.
Sorting once avoids repeated linear lookups in large plans. -/
def materializePages (pageCount size reserve : Nat) (pages : List BTree.Rowid.Write.Page) : Except Error Bytes := do
  let ordered := pages.mergeSort fun a b => a.number ≤ b.number
  require (ordered.map (·.number) == List.range' 1 pageCount) .verification
  let mut data := ByteArray.empty
  let tail := (Bytes.ofList (List.replicate reserve 0)).data
  for page in ordered do
    require (page.bytes.length + reserve == size) .verification
    data := data ++ (Bytes.ofList page.bytes).data ++ tail
  pure ⟨data⟩

/-- Ordinary pages only. Page one has a placeholder header. -/
def layoutObjects (db : Supported) (target : File.Header) :
    Except Error BTree.Rowid.Write.Plan := do
  let address := pageAddress target
  let usable := target.usableSize
  -- Page one and all rooted catalog entries precede any descendants.
  let mut root := 2
  let mut next := 2 + db.objects.countP (fun obj => obj.tree?.isSome)
  let mut pages := []
  let mut catalog : List BTree.Rowid.Write.Cell := []
  for obj in db.objects do
    let row := obj.schema
    match obj.tree? with
    | none => catalog := ⟨row.rowid, row.payload⟩ :: catalog
    | some tree =>
        let plan ← planTree usable root next tree address
        let payload ← fromOption .verification (remapRoot? row plan.root)
        catalog := ⟨row.rowid, payload⟩ :: catalog
        pages := plan.pages ++ pages
        root := root + 1
        next := plan.next
  let schema ← mapWriter (BTree.Rowid.Write.encode usable 1 next (List.replicate 100 0) catalog.reverse address)
  pure { schema with pages := schema.pages ++ pages }

/-- Frame the ordinary pages and zero-fill reserved pages. For auto-vacuum
this is an intermediate image with *unpopulated* pointer maps. -/
def framePlan (db : Supported) (target : File.Header) : Except Error Bytes := do
  let plan ← layoutObjects db target
  let count := pageAddress target (plan.next - 1)
  require (count < 0xffffffff) (.unsupported "output exceeds SQLite page limit")
  let header := normalizedHeader db count target.pageSize target.reserved
  let header := writeAt 52 4 target.largestRoot header
  let header := writeAt 64 4 (if target.incrementalVacuum then 1 else 0) header
  let mut pages := plan.pages.map fun p =>
    if p.number == 1 then { p with bytes := header ++ p.bytes.drop 100 } else p
  if target.autoVacuum || target.lockPage ≤ count then
    let blank := List.replicate target.usableSize 0
    for n in [2:count+1] do
      if n == target.lockPage || target.isPointerMapPage n then
        pages := ⟨n, blank⟩ :: pages
  materializePages count target.pageSize target.reserved pages

def encodeSupported (db : Supported) (opt : Options := {}) : Except Error Bytes := do
  let (size, reserve) ← opt.geometry db.image.header
  let target := { db.image.header with pageSize := size, reserved := reserve }
  require (!target.autoVacuum) (.unsupported "pointer-map output is not admitted")
  framePlan db target

end Silmaril.Formats.Sqlite.Vacuum
