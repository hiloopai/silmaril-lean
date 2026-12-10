module

public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Formats.Sqlite.File.Observation.Thms

/-!
# Observable-byte adapter for SQLite page trees

This file is deliberately an adapter, not a second tree model.  The byte carrier is the
`PageTree.Store` from the page-tree backend; all transport goes through that backend's
existing flattening and offset theorems:

* `Store.toList_ofList` / `Store.byte?_ofList` and `Store.byte?_eq_toList` for canonical
  512-byte chunk flattening;
* `Image.pageByte?_eq_store`, `Image.pageReadLE?_eq_store`, and `Image.pageReadBE?_eq_store`
  for page-offset lookup;
* `Image.usableByte?_reserved_tail` for the reserved-tail/default-domain convention.

Sparse/default bytes are not added by this adapter: observations are `none` outside
`Store.logicalLen`, and usable-page observations reject reserved tails.  Canonicalization claims are
therefore stated only after passing through the backend's `Store.ofList`/`Store.ofBytes` maps and the
canonical `ObservableBytes.bytesModel` snapshot.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree.Observation

open Silmaril.Formats
open Silmaril.Formats.Sqlite.File.Observation
open Silmaril.Formats.Sqlite.PageTree

namespace Store

/-- The page-tree store as a `File.View.Ops`: slicing canonicalizes through `Store.ofList` and
therefore uses the backend's existing 512-byte chunk packing, not a new tree representation. -/
instance : File.View.Ops Store where
  extent store := store.logicalLen
  byte? store offset := store.byte? offset
  sub? store offset count :=
    if offset + count ≤ store.logicalLen then
      some (Store.ofList ((store.toList.drop offset).take count))
    else none

/-- Page-tree store views are dense over `logicalLen`, fail outside it, and slices have exact
length/offset lookup by the backend flattening theorem `Store.byte?_eq_toList`. -/
instance : File.View.LawfulOps Store where
  byte?_in store offset inside := by
    change offset < store.logicalLen at inside
    have hlen : store.toList.length = store.logicalLen := by
      unfold Store.toList
      have h := Silmaril.KBytes.length_toList store.bytes store.wf
      rw [store.len_eq] at h
      exact h
    refine ⟨store.toList[offset]'(by rw [hlen]; exact inside), ?_⟩
    change store.byte? offset = some store.toList[offset]
    rw [Store.byte?_eq_toList]
    exact List.getElem?_eq_getElem (by rw [hlen]; exact inside)
  byte?_out store offset outside := by
    change store.logicalLen ≤ offset at outside
    change store.byte? offset = none
    rw [Store.byte?_eq_toList]
    apply List.getElem?_eq_none
    unfold Store.toList
    have h := Silmaril.KBytes.length_toList store.bytes store.wf
    rw [store.len_eq] at h
    omega
  sub?_in store offset count inside := by
    change offset + count ≤ store.logicalLen at inside
    refine ⟨Store.ofList ((store.toList.drop offset).take count), ?_⟩
    change (if offset + count ≤ store.logicalLen then
        some (Store.ofList ((store.toList.drop offset).take count)) else none) = _
    simp [inside]
  sub?_out store offset count outside := by
    change ¬ offset + count ≤ store.logicalLen at outside
    change (if offset + count ≤ store.logicalLen then
        some (Store.ofList ((store.toList.drop offset).take count)) else none) = none
    simp [outside]
  sub?_extent {store offset count part} h := by
    change (if offset + count ≤ store.logicalLen then
        some (Store.ofList ((store.toList.drop offset).take count)) else none) = some part at h
    split at h
    · rename_i inside
      have hp : part = Store.ofList ((store.toList.drop offset).take count) := (Option.some.inj h).symm
      subst part
      change (Store.ofList ((store.toList.drop offset).take count)).logicalLen = count
      rw [Store.logicalLen_ofList, List.length_take, List.length_drop]
      have hlen : store.toList.length = store.logicalLen := by
        unfold Store.toList
        have ht := Silmaril.KBytes.length_toList store.bytes store.wf
        rw [store.len_eq] at ht
        exact ht
      omega
    · simp at h
  sub?_byte? {store offset count part} h i hi := by
    change (if offset + count ≤ store.logicalLen then
        some (Store.ofList ((store.toList.drop offset).take count)) else none) = some part at h
    split at h
    · have hp : part = Store.ofList ((store.toList.drop offset).take count) := (Option.some.inj h).symm
      subst part
      change (Store.ofList ((store.toList.drop offset).take count)).byte? i = store.byte? (offset + i)
      rw [Store.byte?_ofList, Store.byte?_eq_toList]
      simp [hi, List.getElem?_drop]
    · simp at h

/-- A page-tree store as finite observable bytes.  This is the actual backend store, not a
parallel byte-tree representation. -/
def observableBytes : ObservableBytes := ObservableBytes.ofViewOps Store

/-- The terminal-map snapshot of a page-tree store is exactly its backend flattening to `Bytes`.
This is the bridge from the categorical terminal object to the concrete `PageTree.Store.toList`
observation. -/
theorem snapshotBytes_eq_ofList (store : Store) :
    observableBytes.snapshotBytes store = Bytes.ofList store.toList := by
  apply Bytes.ext
  apply List.ext_getElem?
  intro offset
  calc
    (observableBytes.snapshotBytes store).toList[offset]? = observableBytes.byte? store offset :=
      ObservableBytes.snapshotBytes_get? observableBytes store offset
    _ = store.toList[offset]? := Store.byte?_eq_toList store offset
    _ = (Bytes.ofList store.toList).toList[offset]? := by simp

/-- Canonical 512-byte chunk construction followed by the terminal snapshot gives back the
original byte list.  The proof reuses `Store.toList_ofList`, whose proof goes through
`KBytes.chunksBytes`/`packChunks` flattening. -/
@[simp] theorem snapshotBytes_ofList (bytes : List UInt8) :
    observableBytes.snapshotBytes (Store.ofList bytes) = Bytes.ofList bytes := by
  rw [snapshotBytes_eq_ofList]
  simp

/-- Canonical construction from the project `Bytes` wrapper is an observational retraction. -/
@[simp] theorem snapshotBytes_ofBytes (bytes : Bytes) :
    observableBytes.snapshotBytes (Store.ofBytes bytes) = bytes := by
  rw [snapshotBytes_eq_ofList]
  simp [Store.ofBytes]

/-- Concrete group-of-eight fact for 4 KiB pages: eight canonical 512-byte chunks flatten back to
the supplied 4096-byte list.  This is not a new grouping implementation; it is just the page-tree
backend's `chunksBytes_packChunks` theorem specialized to `4096 = 8 * 512`. -/
theorem chunksBytes_packChunks_group8_4096 (bytes : List UInt8) (hlen : bytes.length = 4096) :
    Silmaril.KBytes.chunksBytes chunkSize 4096 (packChunks chunkSize bytes) = bytes := by
  rw [← hlen]
  exact chunksBytes_packChunks (by decide : 0 < chunkSize) bytes

/-- Offset lookup after canonical construction is ordinary list lookup. -/
@[simp] theorem byte?_ofList_offset (bytes : List UInt8) (offset : Nat) :
    observableBytes.byte? (Store.ofList bytes) offset = bytes[offset]? := by
  exact Store.byte?_ofList bytes offset

end Store

namespace Config

/-- The standard 4 KiB, no-reserved-tail page-tree configuration: one SQLite page is eight
canonical 512-byte chunks. -/
def cfg4096 : Config :=
  { pageExp := 3, pageExp_le := by decide, reserved := 0, reserved_le := by decide }

@[simp] theorem cfg4096_pageSize : cfg4096.pageSize = 4096 := rfl
@[simp] theorem cfg4096_pageChunks : cfg4096.pageChunks = 8 := rfl
@[simp] theorem cfg4096_usableSize : cfg4096.usableSize = 4096 := rfl

end Config

namespace Image

/-- Page byte lookup transports through the store-level observable-byte adapter at the backend's
physical offset. -/
theorem pageByte?_eq_observableByte {image : Image} {pageNumber byteOffset : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hoff : byteOffset < image.cfg.pageSize) :
    image.pageByte? pageNumber byteOffset =
      Store.observableBytes.byte? image.store (image.cfg.physicalOffset pageNumber byteOffset) := by
  exact Image.pageByte?_eq_store hpage0 hpage hoff

/-- Little-endian page reads reduce to store reads at the backend's physical offset. -/
theorem pageReadLE?_eq_observableStore {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadLE? pageNumber byteOffset width =
      image.store.readLE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  exact Image.pageReadLE?_eq_store hpage0 hpage hwidth

/-- Big-endian page reads reduce to store reads at the backend's physical offset. -/
theorem pageReadBE?_eq_observableStore {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadBE? pageNumber byteOffset width =
      image.store.readBE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  exact Image.pageReadBE?_eq_store hpage0 hpage hwidth

/-- Reserved tails are outside the usable observation domain; the adapter preserves the backend's
explicit `none` convention rather than filling sparse/default bytes. -/
theorem usableByte?_reserved_tail_none {image : Image} {pageNumber usableOffset : Nat}
    (hoff : image.cfg.usableSize ≤ usableOffset) :
    image.usableByte? pageNumber usableOffset = none :=
  Image.usableByte?_reserved_tail hoff

end Image

end Silmaril.Formats.Sqlite.PageTree.Observation
