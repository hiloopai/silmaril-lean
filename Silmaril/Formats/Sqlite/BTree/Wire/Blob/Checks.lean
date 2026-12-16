module
import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Representation
import Silmaril.Prelude.Blob.Length.Thms
import Silmaril.Prelude.Blob.Bytemuck.Thms
meta import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Representation
meta import Silmaril.Data.IncludeBytes

/-! Physical images from the stock SQLite interior-page and overflow fixtures. -/

namespace Silmaril.Formats.Sqlite.BTree.Wire
open Integrity.Ownership (Frame)

variable {f : Frame} {n : Nat} (p : Local.Page f n)

example : FinBlob f.header.pageSize := p
example (c : Local.Cell p) : KnownBlob := c
example : Blob.width (Local.IndexLeaf f n) = f.header.pageSize := rfl
example : StructLayout.Representative (Packed (Local.Page f n)) := inferInstance
example : Blob.NoUninit (Local.Page f n) := inferInstance
example (b : ByteArray) : (layoutRep (Local.Page f n)).valid p b ↔
    Blob.IsImage p (Blob.ofBytes b) := WireRep.fixed_agrees _ p b
example (x : Local.PageBytes f n) :
    Blob.Decoder.decode? (WireBytes.codec _ _) (Blob.bytes x) = some x :=
  WireBytes.decode?_encode x

example : True := by
  fail_if_success have := (inferInstance : Blob.Sized File.Image)
  fail_if_success have := (inferInstance : Blob.Sized (Local.Cell p))
  fail_if_success have := (inferInstance : BlobLike LogicalPage)
  fail_if_success have := (inferInstance : Blob.Bytes CellView)
  fail_if_success have := (inferInstance : Blob.Pod (Local.Page f n))
  trivial

private meta def ordinary := include_bytes "../../../Integrity/Interior/data/table-index.db"
private meta def spilled := include_bytes "../../../Integrity/Overflow/data/overflow-table.db"

private meta def page (n : Nat) : Option (PageKind × Nat) := do
  let i ← File.Image.Checked.decode? ordinary
  let p ← Local.readImage? i.image n
  let copy ← WireBytes.readAt? i.image.header.pageSize
    (Local.decodePage? (.ofImage i.image) n) i ((n - 1) * i.image.header.pageSize)
  let full ← i.image.pageBytes? n
  guard (Blob.bytes p == Blob.bytes full)
  guard (Blob.bytes copy == Blob.bytes p && Blob.bytes copy.value == Blob.bytes p)
  guard (Blob.bytes p.headerBytes == (Blob.bytes p).extract (Integrity.headerOffset n)
    p.view.pointerArraySpan.start)
  for j in List.range p.view.cells.length do
    let c ← p.cell? j
    guard (if p.view.kind.isInterior then c.interior?.isSome else c.leaf?.isSome)
    let detached ← WireBytes.readAt? c.span.length (decodeCell? p.view.usableSize p.view.kind)
      p c.span.start
    guard (Blob.bytes c == Blob.bytes detached && c.view.rowid? == detached.value.rowid?)
  guard (p.cell? p.view.cells.length).isNone
  return (p.view.kind, p.view.pointerArraySpan.start)

#guard page 1 == some (.tableLeaf, 108)
#guard page 2 == some (.tableInterior, 12)
#guard page 3 == some (.indexInterior, 12)
#guard page 4 == some (.indexLeaf, 8)
#guard page 6 == some (.tableLeaf, 8)
#guard (page 0).isNone && (page 20).isNone

private meta def extra := ordinary ++ ordinary.extract 0 512
#guard (File.Image.Checked.decode? extra).any fun i =>
  Blob.bytes i == extra && i.image.pageCount == 19 && i.image.physicalPageCount == 20 &&
    (i.image.page? 20).isNone
#guard (File.Image.Checked.decode? (ordinary.extract 0 (ordinary.size - 1))).isNone
#guard (File.Image.Checked.decode? (ordinary.set! 0 0)).isNone
#guard (File.Image.Checked.decode? .empty).isNone
#guard (File.read? ⟨.empty⟩).any fun d => (Blob.bytes d).isEmpty

private meta def boundary (size reserve : Nat) : Option Nat := do
  let i ← File.parse? ⟨ordinary⟩
  let u := size - reserve
  let h : Array UInt8 := #[13, 0, 0, 0, 0, UInt8.ofNat (u / 256), UInt8.ofNat u, 0]
  let b : ByteArray := ⟨h ++ Array.replicate (u - 8) 0 ++ Array.replicate reserve 165⟩
  let f : Frame := ⟨{ i.header with pageSize := size, reserved := reserve }, i.pageCount⟩
  let reader := Local.decodePage? f 2
  let x ← WireBytes.decode? size reader b
  guard (Blob.bytes x.value == b && (WireBytes.decode? size reader (b.extract 0 (size-1))).isNone)
  return x.value.view.header.contentStart

#guard boundary 65536 0 == some 65536
#guard boundary 512 32 == some 480
#guard (boundary 512 33).isNone

-- Two spellings of the same rowid, plus short, padded and overlong cells.
private meta def rowid (b : ByteArray) : Option Int64 := do
  let x ← WireBytes.decode? b.size (decodeCell? 512 .tableInterior) b
  guard (Blob.bytes x == b)
  x.value.rowid?

#guard rowid ⟨#[0,0,0,2,1]⟩ == some 1
#guard rowid ⟨#[0,0,0,2,128,1]⟩ == some 1
#guard (rowid ⟨#[0,0,0,2,128]⟩).isNone
#guard (rowid ⟨#[0,0,0,2,1,0]⟩).isNone
#guard (decodeCell? 512 .indexLeaf ⟨#[1,77,165]⟩).isNone
#guard (WireBytes.decode? 4 (decodeCell? 512 .indexLeaf) ⟨#[1,77,165,166]⟩).any
  fun c => Blob.bytes c == ⟨#[1,77,165,166]⟩

private theorem padded : Valid (CellBytes 512 .indexLeaf 4)
    (Blob.ofBytes ⟨#[1,77,165,166]⟩) := by
  apply (WireBytes.valid_iff _).mpr
  decide +kernel

private theorem short : ¬ Valid (CellBytes 512 .indexLeaf 3)
    (Blob.ofBytes ⟨#[1,77,165]⟩) := by
  rw [WireBytes.valid_iff]
  decide +kernel

private meta def overflow : Option Bool := do
  let i ← File.parse? ⟨spilled⟩
  let p ← Local.readImage? i 11
  let c ← p.cell? 0
  let v ← c.view.payload?
  let all ← v.readOverflow? (.ofBytes i.source) (Tree.overflowGeometry i) p.view.page
  let a ← OverflowPage.read? i 9 (v.length - v.localLength)
  let b ← OverflowPage.read? i a.next (v.length - v.localLength - a.chunk.length)
  return v.firstOverflow? == some 9 && all.pages == [9,10] && b.next == 0 &&
    Blob.byteLength all == 986 && Blob.byteLength v == 39 &&
    (Blob.bytes all).data.toList == (Blob.bytes v).data.toList ++ a.chunk ++ b.chunk &&
    Blob.bytes a == spilled.extract (8*512) (9*512) && (Blob.bytes b).size == 512 &&
    (OverflowPage.read? i 9 508).isNone && (OverflowPage.read? i 10 509).isNone

#guard overflow == some true

end Silmaril.Formats.Sqlite.BTree.Wire
