module

public import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Image.Blob.Thms
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Thms

/-! Reading a whole page, a header and an addressed cell. -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire

theorem PayloadView.assembled_size (v : PayloadView) {file page : File.View}
    {g : Integrity.Overflow.Geometry} {p : Integrity.Overflow.Payload} (hc : 0 < g.content)
    (h : v.readOverflow? file g page = some p) : Blob.byteLength p = v.length :=
  Integrity.Overflow.payloadAt_bytes_length ((Integrity.Overflow.readPayload?_eq_some_iff hc).mp h)

theorem decodeCell?_iff (u : Nat) (k : PageKind) (b : ByteArray) (c : CellView) :
    decodeCell? u k b = some c ↔ readCellView? (.ofByteArray b) u k 0 = some c ∧
      c.coherentOk u = true ∧ c.span.length = b.size := by
  simp [decodeCell?, Option.filter_eq_some_iff]

namespace Local
variable {f : Integrity.Ownership.Frame} {n : Nat} {p : Page f n}

theorem read?_source {v : File.View} (h : read? f n v = some p) : p.view.page = v :=
  (wire_iff.mp (read_iff.mp h)).1.source

theorem readImage?_readBoth {i : File.Image} {q : Page (.ofImage i) n}
    (h : readImage? i n = some q) :
    Blob.ReadBoth (Blob.segment ⟨(n - 1) * i.header.pageSize, i.header.pageSize⟩) i q := by
  obtain ⟨v, hv, hq⟩ := Option.bind_eq_some_iff.mp h
  rw [← read?_source hq] at hv
  exact (Blob.readBoth_segment_iff _ i q).mpr
    ((Blob.readBoth_segment_iff _ i q.view.page).mp (File.Image.page?_readBoth hv))

theorem PageBytes.bytes_value (s : PageBytes f n) : Blob.bytes s.value = Blob.bytes s := by
  change (Blob.bytes s.value.view.page) = s.data
  rw [read?_source s.decoded]
  change s.data.extract 0 (0 + s.data.size) = s.data
  rw [Nat.zero_add, ByteArray.extract_zero_size]

theorem Page.readBoth_header (q : Page f n) :
    Blob.ReadBoth (Blob.segment ⟨Integrity.headerOffset n, q.view.kind.headerSize⟩)
      q q.headerBytes :=
  (Blob.readBoth_segment_iff _ q q.headerBytes).mpr ((Blob.readBoth_segment_iff _ q.view.page q.headerBytes).mp
    (q.view.page.readBoth_sliceBytes ⟨Integrity.headerOffset n, q.view.kind.headerSize⟩ q.header_fits))

theorem Cell.readBoth (c : Cell p) : Blob.ReadBoth (Blob.segment c.span) p c :=
  (Blob.readBoth_segment_iff _ p c).mpr ((Blob.readBoth_segment_iff _ p.view.page c.storage).mp
    (p.view.page.readBoth_sliceBytes c.span c.fits))

theorem Page.logical_image (q : Page f n) : Blob.IsImage q.view.forget (Blob.toBlob q) :=
  ⟨f, n, q, rfl, rfl⟩

theorem Page.header_image (q : Page f n) : Blob.IsImage q.view.header (Blob.toBlob q.headerBytes) :=
  ⟨f, n, q, rfl, rfl⟩

theorem Cell.image (c : Cell p) : Blob.IsImage c.view (Blob.toBlob c) :=
  .inr ⟨f, n, p, c, rfl, rfl⟩

theorem Cell.leaf_image (c : Cell p) {x : Integrity.Cell} (h : c.leaf? = some x) :
    Blob.IsImage x (Blob.toBlob c) := ⟨f, n, p, c, h, rfl⟩

theorem Cell.interior_image (c : Cell p) {x : Integrity.Interior.Cell} (h : c.interior? = some x) :
    Blob.IsImage x (Blob.toBlob c) := ⟨f, n, p, c, h, rfl⟩

end Local

theorem Header.image_size {h : Header} {b : Blob} (hb : Blob.IsImage h b) :
    b.length = h.kind.headerSize := by
  obtain ⟨_, _, _, rfl, mem⟩ := hb
  exact Blob.Sized.size_eq mem

theorem CellView.image_size {c : CellView} {b : Blob} (hb : Blob.IsImage c b) :
    b.length = c.span.length := by
  rcases hb with ⟨u, k, read⟩ | ⟨_, _, _, _, rfl, mem⟩
  · exact ((decodeCell?_iff _ _ _ _).mp read).2.2.symm
  · exact Blob.DynSized.size_eq mem

theorem CellBytes.image {u len : Nat} {k : PageKind} (c : CellBytes u k len) :
    Blob.IsImage c.value (Blob.toBlob c) := by
  left
  refine ⟨u, k, ?_⟩
  rw [Blob.toBlob_eq_ofBytes, Blob.out_ofBytes]; exact c.decoded

end Silmaril.Formats.Sqlite.BTree.Wire
