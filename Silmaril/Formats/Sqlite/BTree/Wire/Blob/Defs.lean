module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms
public import Silmaril.Formats.Sqlite.File.Image.Blob.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Blob.Bounds

/-! SQLite b-tree images. Page-local storage, the local payload prefix and
the reconstructed payload are three different byte strings. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite

namespace Integrity.Overflow

/-- Reassembled bytes only. The page numbers are provenance. -/
def Payload.contents (p : Payload) : ByteArray := ⟨p.bytes.toArray⟩

instance : Blob.Image Payload := Blob.imageOfBytes Payload.contents
instance : Blob.Bytes Payload := Blob.Bytes.ofFn Payload.contents
instance : Blob.DynSized Payload :=
  ⟨fun p => p.bytes.length, Blob.DynSized.ofBytes.inhabitedImage, Blob.DynSized.ofBytes.size_eq⟩

end Integrity.Overflow

namespace BTree.Wire

instance : Blob.Image PageView := Blob.imageOfBytes (Blob.bytes ∘ PageView.page)
instance : Blob.Bytes PageView := Blob.Bytes.ofFn (Blob.bytes ∘ PageView.page)
instance : Blob.DynSized PageView :=
  ⟨fun p => p.page.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun h => (Blob.DynSized.ofBytes.size_eq h).trans (File.View.materialize_length _)⟩

/-- Only the local payload bytes, excluding the overflow pointer. -/
instance : Blob.Image PayloadView := Blob.imageOfBytes (Blob.bytes ∘ PayloadView.localView)
instance : Blob.Bytes PayloadView := Blob.Bytes.ofFn (Blob.bytes ∘ PayloadView.localView)
instance : Blob.DynSized PayloadView :=
  ⟨fun p => p.localView.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun h => (Blob.DynSized.ofBytes.size_eq h).trans (File.View.materialize_length _)⟩

/-- Read an entire detached cell at relative offset zero, including SQLite's
four-byte minimum. The supplied usable size controls the local/spill split. -/
def decodeCell? (usable : Nat) (kind : PageKind) (b : ByteArray) : Option CellView :=
  (readCellView? (.ofByteArray b) usable kind 0).filter fun c =>
    c.coherentOk usable && c.span.length == b.size

abbrev CellBytes (usable : Nat) (kind : PageKind) (len : Nat) :=
  WireBytes len (decodeCell? usable kind)

namespace Local
open Integrity.Ownership (Frame)
variable {f : Frame} {n : Nat} {k : PageKind}

instance : Silmaril.Image PageView (Page f n) := .ofFn Page.view
instance : Canon PageView (Page f n) := .ofFn Page.view
instance : Silmaril.Image LogicalPage (Page f n) := .ofFn (PageView.forget ∘ Page.view)
instance : Canon LogicalPage (Page f n) := .ofFn (PageView.forget ∘ Page.view)

instance : Blob.Image (Page f n) := Blob.imageOfBytes (Blob.bytes ∘ Page.view)
instance : Blob.Bytes (Page f n) := Blob.Bytes.ofFn (Blob.bytes ∘ Page.view)
instance : Blob.Sized (Page f n) := Blob.Sized.ofBytes f.header.pageSize fun p =>
  (p.view.page.materialize_length).trans p.layout.2.1

instance : Blob.Image (OfKind f n k) := Blob.imageOfBytes fun p => Blob.bytes p.val
instance : Blob.Bytes (OfKind f n k) := Blob.Bytes.ofFn fun (p : OfKind f n k) => Blob.bytes p.val
instance : Blob.Sized (OfKind f n k) :=
  Blob.Sized.ofBytes f.header.pageSize fun p => Blob.bytes_size p.val

/-- A standalone page. Backing-view equality includes the origin, so decoding
a copied page need not reproduce a file-relative Page definitionally. -/
def decodePage? (f : Frame) (n : Nat) (b : ByteArray) := read? f n (.ofByteArray b)

abbrev PageBytes (f : Frame) (n : Nat) := WireBytes f.header.pageSize (decodePage? f n)

theorem Page.header_fits (p : Page f n) :
    Integrity.headerOffset n + p.view.kind.headerSize ≤ p.view.page.length :=
  Proofs.SqlitePage.header p

/-- Page 1 has a separate database header. The b-tree header ends where
the pointer array begins. -/
def Page.headerBytes (p : Page f n) : Blob.FixedBytes p.view.kind.headerSize :=
  p.view.page.sliceBytes ⟨Integrity.headerOffset n, p.view.kind.headerSize⟩
    p.header_fits

/-- Addressed cell in pointer-array order. Padding and the optional first
overflow link belong to its physical image. -/
structure Cell (p : Page f n) where
  index : Fin p.view.cells.length

namespace Cell
variable {p : Page f n}

def view (c : Cell p) : CellView := p.view.cells.get c.index

instance : Silmaril.Image CellView (Cell p) := .ofFn view
instance : Canon CellView (Cell p) := .ofFn view

/-- Match the logical observation by pointer-array position and address.
The leaf model may report size zero for unsupported or spilled records. -/
def leaf? (c : Cell p) : Option Integrity.Cell :=
  match p.view.logical with
  | .leaf l => l.cells[c.index.val]?.filter fun v => v.offset == c.view.offset
  | _ => none

def interior? (c : Cell p) : Option Integrity.Interior.Cell :=
  match p.view.logical with
  | .interior l => l.cells[c.index.val]?.filter fun v => v.offset == c.view.offset
  | _ => none

def span (c : Cell p) : Silmaril.Span := ⟨c.view.span.start, c.view.span.length⟩

theorem fits (c : Cell p) : c.span.Fits p.view.page.length :=
  Proofs.SqlitePage.cell p c.view (List.get_mem _ _)

def storage (c : Cell p) : Blob.FixedBytes c.span.length :=
  p.view.page.sliceBytes c.span c.fits

def contents (c : Cell p) : ByteArray := c.storage.data

instance : Blob.Image (Cell p) := Blob.imageOfBytes contents
instance : Blob.Bytes (Cell p) := Blob.Bytes.ofFn contents
instance : Blob.DynSized (Cell p) :=
  ⟨fun c => c.span.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun {c _} h => (Blob.DynSized.ofBytes.size_eq h).trans c.storage.size_eq⟩
end Cell

def Page.cell? (p : Page f n) (i : Nat) : Option (Cell p) :=
  if h : i < p.view.cells.length then some ⟨⟨i, h⟩⟩ else none

end Local

/-- Possible physical sources in an admitted local page. These relations
make no choice of spelling or implicit global geometry. -/
instance : Blob.Image LogicalPage := ⟨fun x b =>
  ∃ f n, ∃ p : Local.Page f n, p.view.logical = x ∧ Blob.IsImage p b⟩

instance : Blob.Image Integrity.Leaf := ⟨fun l => Blob.IsImage (.leaf l : LogicalPage)⟩
instance : Blob.Image Integrity.Interior.Node := ⟨fun l => Blob.IsImage (.interior l : LogicalPage)⟩

instance : Blob.Image Integrity.Cell := ⟨fun x b =>
  ∃ f n, ∃ p : Local.Page f n, ∃ c : Local.Cell p, c.leaf? = some x ∧ Blob.IsImage c b⟩

instance : Blob.Image Integrity.Interior.Cell := ⟨fun x b =>
  ∃ f n, ∃ p : Local.Page f n, ∃ c : Local.Cell p, c.interior? = some x ∧ Blob.IsImage c b⟩

instance : Blob.Image Header := ⟨fun x b =>
  ∃ f n, ∃ p : Local.Page f n, p.view.header = x ∧ Blob.IsImage p.headerBytes b⟩

/-- A cell may be addressed inside a checked page, or read at offset zero
as a complete detached span. Interior cells need not retain the spelling of
the rowid varint. -/
instance : Blob.Image CellView := ⟨fun x b =>
  (∃ u k, decodeCell? u k b.out = some x) ∨
  ∃ f n, ∃ p : Local.Page f n, ∃ c : Local.Cell p, c.view = x ∧ Blob.IsImage c b⟩

end BTree.Wire
end Silmaril.Formats.Sqlite
