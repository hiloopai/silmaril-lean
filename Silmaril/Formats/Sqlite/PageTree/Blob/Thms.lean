module

public import Silmaril.Formats.Sqlite.PageTree.Blob.Defs
import Silmaril.Proofs.Formats.Sqlite.PageTree.Blob.Windows

/-! Exact storage extents, bounded subreads and logical page selection. -/

public section
namespace Silmaril.Formats.Sqlite.PageTree

@[simp] theorem Store.byteLength (s : Store) : Blob.byteLength s = s.logicalLen := rfl

@[simp] theorem Store.bytes_ofBytes (b : Bytes) : Blob.bytes (Store.ofBytes b) = b.data := by
  change ByteArray.mk ((Store.ofBytes b).toList.toArray) = _
  rw [Store.toList_ofBytes]; rfl

theorem Store.byte?_bytes (s : Store) (j : Nat) : s.byte? j = (Blob.bytes s)[j]? := by
  rw [s.byte?_eq_toList]
  change s.toList[j]? = s.toList.toArray[j]?
  simp

@[simp] theorem Image.byteLength (i : Image) : Blob.byteLength i = i.store.logicalLen := rfl

theorem Image.valEq_store (i : Image) : Blob.ValEq i i.store :=
  (Blob.valEq_iff_bytes_eq _ _).2 rfl

namespace StoreView

@[simp] theorem byteLength (v : StoreView) : Blob.byteLength v = v.length := rfl

theorem contents_eq (v : StoreView) :
    v.contents = v.store.contents.extract v.start (v.start + v.length) :=
  Proofs.Formats.Sqlite.PageTree.contents_eq v

theorem byte?_bytes (v : StoreView) (j : Nat) : v.byte? j = (Blob.bytes v)[j]? := by
  change _ = (v.store.bytes.slice v.start v.length).toList.toArray[j]?
  rw [KBytes.toList_slice _ _ _ v.store.wf (v.store.len_eq.symm ▸ v.bounded)]
  simp [StoreView.byte?, Store.byte?_eq_toList, Store.toList, List.getElem?_take]

theorem readBoth_store (v : StoreView) :
    Blob.ReadBoth (Blob.segment ⟨v.start, v.length⟩) v.store v := by
  have hit : (Span.mk v.start v.length).Fits (Blob.bytes v.store).size :=
    v.store.contents_size.symm ▸ v.bounded
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left hit]; exact congrArg some v.contents_eq.symm

theorem sub?_isSome (v : StoreView) (off len : Nat) :
    (v.sub? off len).isSome ↔ off + len ≤ v.length := by
  simp [sub?]

theorem readBoth_sub? {v w : StoreView} {off len : Nat} (h : v.sub? off len = some w) :
    Blob.ReadBoth (Blob.segment ⟨off, len⟩) v w :=
  Proofs.Formats.Sqlite.PageTree.sub_read h

end StoreView

namespace Image

variable {i : Image} {n : Nat} {v : StoreView}

theorem fullView?_isSome (i : Image) (n : Nat) :
    (File.Image.fullView? i n).isSome ↔ 0 < n ∧ n ≤ i.logicalPageCount ∧
      i.cfg.physicalOffset n 0 + i.cfg.pageSize ≤ i.store.logicalLen :=
  Proofs.Formats.Sqlite.PageTree.full_isSome i n

/-- A complete physical page is required even for a shorter usable prefix. -/
theorem usableView?_isSome (i : Image) (n : Nat) :
    (File.Image.usableView? i n).isSome = (File.Image.fullView? i n).isSome :=
  Proofs.Formats.Sqlite.PageTree.usable_isSome i n

theorem fullView?_spec (h : File.Image.fullView? i n = some v) :
    v.store = i.store ∧ v.start = i.cfg.physicalOffset n 0 ∧ v.length = i.cfg.pageSize :=
  Proofs.Formats.Sqlite.PageTree.full_spec h

theorem usableView?_spec (h : File.Image.usableView? i n = some v) :
    v.store = i.store ∧ v.start = i.cfg.physicalOffset n 0 ∧ v.length = i.cfg.usableSize :=
  Proofs.Formats.Sqlite.PageTree.usable_spec h

theorem pageByte?_bytes (h : File.Image.fullView? i n = some v) (j : Nat) :
    i.pageByte? n j = (Blob.bytes v)[j]? :=
  (Proofs.Formats.Sqlite.PageTree.full_byte h j).trans (v.byte?_bytes j)

theorem usableByte?_bytes (h : File.Image.usableView? i n = some v) (j : Nat) :
    i.usableByte? n j = (Blob.bytes v)[j]? :=
  (Proofs.Formats.Sqlite.PageTree.usable_byte h j).trans (v.byte?_bytes j)

theorem readBoth_view (h : v.store = i.store) :
    Blob.ReadBoth (Blob.segment ⟨v.start, v.length⟩) i v := by
  rw [Blob.readBoth_segment_iff, show Blob.bytes i = Blob.bytes v.store from congrArg Store.contents h.symm]
  exact (Blob.readBoth_segment_iff _ _ _).1 v.readBoth_store

theorem readBoth_full (h : File.Image.fullView? i n = some v) :
    Blob.ReadBoth (Blob.segment ⟨i.cfg.physicalOffset n 0, i.cfg.pageSize⟩) i v := by
  obtain ⟨e, a, b⟩ := fullView?_spec h
  rw [← a, ← b]; exact readBoth_view e

theorem readBoth_usable (h : File.Image.usableView? i n = some v) :
    Blob.ReadBoth (Blob.segment ⟨i.cfg.physicalOffset n 0, i.cfg.usableSize⟩) i v := by
  obtain ⟨e, a, b⟩ := usableView?_spec h
  rw [← a, ← b]; exact readBoth_view e

end Image

namespace StoragePageView

variable {P : Type} [StoragePage P]

@[simp] theorem byteLength (v : StoragePageView P) : Blob.byteLength v = v.length := rfl

theorem byte?_bytes (v : StoragePageView P) (j : Nat) : v.byte? j = (Blob.bytes v)[j]? := by
  change _ = v.contents.data[j]?
  simp [StoragePageView.byte?, StoragePageView.contents, Array.getElem?_ofFn]

theorem sub?_isSome (v : StoragePageView P) (off len : Nat) :
    (v.sub? off len).isSome ↔ off + len ≤ v.length := by
  simp [sub?]

theorem readBoth_sub? {v w : StoragePageView P} {off len : Nat} (h : v.sub? off len = some w) :
    Blob.ReadBoth (Blob.segment ⟨off, len⟩) v w :=
  Proofs.Formats.Sqlite.PageTree.storage_read h

theorem readBoth_page (v : StoragePageView P) :
    Blob.ReadBoth (Blob.segment ⟨v.start, v.length⟩) (ofPage v.page) v := by
  apply readBoth_sub?
  simp [sub?, ofPage, v.bounded]

end StoragePageView
end Silmaril.Formats.Sqlite.PageTree
