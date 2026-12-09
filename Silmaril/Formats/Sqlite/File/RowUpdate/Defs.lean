module

public import Silmaril.Formats.Sqlite.File.RowUpdate.Physical.Defs
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs

/-! Single-row BLOB replacement in an immutable main database. The caller
supplies a clean, quiescent snapshot with no hot journal. No file is opened,
locked or published here. See https://sqlite.org/fileformat2.html. -/

public section
namespace Silmaril.Formats.Sqlite.File.RowUpdate

open BTree.Rowid

/-- Match the entire stored DDL, including spelling and whitespace. -/
def schema : String := "CREATE TABLE t(id INTEGER PRIMARY KEY, v BLOB)"

structure Request where
  rowid : Int64
  expected : Bytes
  replacement : Bytes

/-- Bind the edits to every byte used during admission. -/
structure Plan where
  private mk ::
  image : Image
  edits : List PagePatch

/-- Reject a stale image even when the addressed field still matches. -/
@[expose] def Plan.apply? (plan : Plan) (current : Bytes) : Option Bytes :=
  if current = plan.image.source then Physical.apply? plan.image plan.edits else none

private def limits : Limits where
  maxPages := 1024
  maxDepth := 2
  maxPayloadBytes := 65536
  maxHeaderBytes := 32

/-- Avoid accepting alternate, overlong serial type or header encodings. -/
private def canonical (record : Record.Parsed) : Bool :=
  let serials := record.columns.toList.flatMap fun c =>
    (Varint.encode (UInt64.ofNat c.code)).toList
  let header := Bytes.ofList (UInt8.ofNat (serials.length + 1) :: serials)
  (record.source.sub? 0 record.headerSize).map View.materialize == some header

/-- A single local schema row excludes auxiliary objects, other tables
(including inbound foreign keys), and schema overflow ownership. -/
private def admit? (source : Bytes) : Option Image := do
  let image ← File.parse? source
  let h := image.header
  guard (h.pageCountValid && image.pageCount == image.physicalPageCount &&
    image.pageCount ≤ limits.maxPages && h.pageSize ≤ 4096 && h.reserved == 0 &&
    h.freelistCount == 0 && h.freelistTrunk == 0 && !h.autoVacuum &&
    h.encoding == .utf8 && h.schemaFormat == 4)
  let page ← image.usablePage? 1
  guard (page.get? 100 == some 13)
  let cursor ← (openCursor image 1 limits).toOption
  let some (key, row, rest) ← cursor.next.toOption | none
  guard (key == 1 && row.source.length ≤ h.usableSize - 35 && canonical row)
  guard ((← rest.next.toOption).isNone)
  guard ((← row.values? .utf8) == #[.text "table", .text "t", .text "t", .integer 2, .text schema])
  return image

/-- At depth two the root's children are the complete leaf sequence.
The cursor checks the tree topology, ownership and key bounds. -/
private def leaves? (image : Image) : Option (List Nat) := do
  let page ← image.usablePage? 2
  if page.get? 0 == some 13 then return [2]
  let root ← Integrity.Interior.read? page page.length 2
  guard (root.kind == .table)
  return root.children

/-- Match the cursor to the physical cells in order. Exhaust it even when
the target was first. With no freelist or pointer maps, every page must be
accounted for by the catalog leaf, table nodes and distinct overflow chains. -/
private def locate? (image : Image) (request : Request) : Option Physical.Site := do
  let mut cursor ← (openCursor image 2 limits).toOption
  let leaves ← leaves? image
  let mut pages := 2 + if leaves == [2] then 0 else leaves.length
  let mut found : Option Physical.Site := none
  for number in leaves do
    let page ← image.usablePage? number
    guard (page.get? 0 == some 13)
    let count ← page.be? 3 2
    for i in [:count] do
      let some (key, row, rest) ← cursor.next.toOption | none
      cursor := rest
      let start ← page.be? (8 + 2 * i) 2
      let (size, some id, pos) ← Integrity.cellHeader? page .table start | none
      guard (key == id && size == row.source.length && canonical row)
      let #[idSlot, field] := row.columns | none
      let .blob _ := Record.serialType field.code | none
      guard (idSlot.code == 0)
      let kept := Integrity.Overflow.localSize .tableLeaf page.length size
      pages := pages + Integrity.Overflow.overflowPages page.length size kept
      if id == request.rowid then
        guard (found.isNone && field.payload.materialize == request.expected)
        found := some (Physical.Site.mk number pos row.headerSize)
  guard ((← cursor.next.toOption).isNone && pages == image.pageCount)
  found

/-- Admit only an existing row with a nonempty equal-width BLOB replacement.
A refusal yields no edits. No SQL execution or durability is implied. -/
def prepare? (source : Bytes) (request : Request) : Option Plan := do
  guard (request.expected.length > 0 && request.expected.length == request.replacement.length)
  let image ← admit? source
  let site ← locate? image request
  let edits ← Physical.patches? image site request.expected request.replacement
  return ⟨image, edits⟩

end Silmaril.Formats.Sqlite.File.RowUpdate
