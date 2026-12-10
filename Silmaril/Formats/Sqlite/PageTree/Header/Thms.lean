module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Formats.Sqlite.PageTree.Thms

/-!
# SQLite header reads over page-tree stores

This is a thin proof bridge between the generic `File.View.Ops` API from the SQLite file layer
and the existing `PageTree.Store` backend.  It does not introduce another reader or another page
adapter: `File.Header.read?` is the reader, and `Store.byte?`/`Store.logicalLen` are the
observations.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats

namespace Store

/-- View the existing page-tree store through the stable SQLite `File.View.Ops` interface.
Slices are canonicalized with the backend's `Store.ofList` constructor, reusing the existing
512-byte chunk packing. -/
instance instFileViewOps : File.View.Ops Store where
  extent store := store.logicalLen
  byte? store offset := store.byte? offset
  sub? store offset count :=
    if offset + count ≤ store.logicalLen then
      some (Store.ofList ((store.toList.drop offset).take count))
    else none

private theorem headerRead_eq_of_byte {V W : Type} [File.View.Ops V] [File.View.Ops W]
    (v : V) (w : W)
    (hExtent : File.View.Ops.extent v = File.View.Ops.extent w)
    (hByte : ∀ i, File.View.Ops.byte? v i = File.View.Ops.byte? w i) :
    File.Header.read? v = File.Header.read? w := by
  unfold File.Header.read? File.View.readBE? File.View.byte? File.View.extent
  rw [hExtent]
  simp [hByte]

/-- The concrete `File.View` over a freshly packed byte list observes the same optional bytes as
the list model. -/
@[simp] theorem viewOfList_byte? (bytes : List UInt8) (offset : Nat) :
    File.View.byte? (File.View.ofBytes (Bytes.ofList bytes)) offset = bytes[offset]? := by
  unfold File.View.byte? File.View.Ops.byte? File.View.instOpsView File.View.ofBytes File.View.get?
  simp only [Bytes.ofList]
  have hlen : ({ data := bytes.toByteArray } : Bytes).length = bytes.length := by simp [Bytes.length]
  by_cases h : offset < bytes.length
  · rw [ite_eq_left (by simpa [hlen])]
    change bytes.toByteArray.data[0 + offset]? = bytes[offset]?
    rw [List.data_toByteArray, Nat.zero_add, List.getElem?_toArray]
  · rw [ite_eq_right (by simpa [hlen] using h), List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Generic SQLite header reading over a page-tree store is exactly compatibility header parsing
of the store's flattened bytes. -/
theorem headerRead?_eq_parseHeader?_toList (store : Store) :
    File.Header.read? store = File.parseHeader? (Bytes.ofList store.toList) := by
  rw [File.parseHeader?_eq_read?_ofBytes]
  apply headerRead_eq_of_byte
  · change store.logicalLen = (File.View.ofBytes (Bytes.ofList store.toList)).length
    simp [File.View.ofBytes]
    unfold Store.toList
    have h := Silmaril.KBytes.length_toList store.bytes store.wf
    rw [store.len_eq] at h
    exact h.symm
  · intro offset
    change store.byte? offset = File.View.byte? (File.View.ofBytes (Bytes.ofList store.toList)) offset
    rw [viewOfList_byte?, Store.byte?_eq_toList]

/-- Header reading after canonical page-tree construction from a list agrees with the existing
byte-string parser. -/
@[simp] theorem headerRead?_ofList (bytes : List UInt8) :
    File.Header.read? (Store.ofList bytes) = File.parseHeader? (Bytes.ofList bytes) := by
  rw [headerRead?_eq_parseHeader?_toList]
  simp

/-- Header reading after canonical page-tree construction from `Bytes` agrees with the existing
byte-string parser. -/
@[simp] theorem headerRead?_ofBytes (bytes : Bytes) :
    File.Header.read? (Store.ofBytes bytes) = File.parseHeader? bytes := by
  rw [Store.ofBytes, headerRead?_ofList, Bytes.ofList_toList]

/-- The backend big-endian store reader agrees with the generic view reader on in-bounds windows;
`File.Header.read?` uses the generic reader. -/
theorem readBE?_eq_view_readBE?_of_le (store : Store) {offset width : Nat}
    (h : offset + width ≤ store.logicalLen) :
    store.readBE? offset width = File.View.readBE? store offset width := by
  unfold Store.readBE? File.View.readBE? File.View.byte? File.View.Ops.byte?
  simp [h]
  rfl

end Store

end Silmaril.Formats.Sqlite.PageTree
