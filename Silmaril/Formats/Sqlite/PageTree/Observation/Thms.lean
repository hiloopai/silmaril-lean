module

public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Prelude.Sector.Storage.Thms

/-!
# Observable-byte adapter for SQLite page trees

This file is deliberately an adapter, not a second tree model.  The byte carrier is the
`PageTree.Store` from the page-tree backend; all transport goes through that backend's
existing flattening and offset theorems:

* `Store.toList_ofList` / `Store.byte?_ofList` and `Store.byte?_eq_toList` for canonical
  512-byte chunk flattening;
* `Image.pageByte?_eq_store`, `Image.pageReadLE?_eq_store`, and `Image.pageReadBE?_eq_store`
  for page-offset lookup;
* `Image.usableByte?_reserved_tail` for the reserved-tail/default-domain convention;
* `StoragePage`'s 4096-byte inventory and `KBytesPage`'s 512-byte fixed-page inventory, connected
  through the same `File.View.Ops` reader and canonical `Store.ofList` normal form.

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

/-- Canonical fixed-length page-tree stores: actual `PageTree.Store` values that are already the
backend's `Store.ofList` normal form and whose logical length is fixed.  This is a checked normal
form over the real 512-byte-chunk store, not a replacement tree model. -/
abbrev CanonicalFixed (n : Nat) : Type :=
  { store : Store // store.logicalLen = n ∧ store = Store.ofList store.toList }

namespace CanonicalFixed

/-- Build the canonical store for a fixed byte function, packed by the page-tree backend into
512-byte chunks. -/
def ofFn {n : Nat} (f : Fin n → UInt8) : CanonicalFixed n :=
  let bytes := List.ofFn f
  ⟨Store.ofList bytes, by simp [bytes], by simp [bytes]⟩

/-- The underlying `Store` view of a canonical fixed store. -/
def view {n : Nat} (store : CanonicalFixed n) : Store := store.1

@[simp] theorem extent_eq {n : Nat} (store : CanonicalFixed n) : store.1.logicalLen = n :=
  store.2.1

/-- Total byte observation at fixed geometry, obtained from the real store lookup. -/
def byte {n : Nat} (store : CanonicalFixed n) (i : Fin n) : UInt8 :=
  (store.1.byte? i.val).getD 0

@[simp] theorem byte_ofFn {n : Nat} (f : Fin n → UInt8) (i : Fin n) :
    byte (ofFn f) i = f i := by
  unfold byte ofFn
  simp

private theorem toList_length {n : Nat} (store : CanonicalFixed n) : store.1.toList.length = n := by
  unfold Store.toList
  have h := Silmaril.KBytes.length_toList store.1.bytes store.1.wf
  rw [store.1.len_eq, store.2.1] at h
  exact h

/-- Canonical fixed stores are extensionally equal when their fixed byte observations agree. -/
theorem ext {n : Nat} (x y : CanonicalFixed n)
    (h : ∀ i, byte x i = byte y i) : x = y := by
  apply Subtype.ext
  rw [x.2.2, y.2.2]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · let idx : Fin n := ⟨i, hi⟩
    have hxsome : x.1.byte? i = some (byte x idx) := by
      unfold byte
      have hxIn : ∃ b, x.1.byte? i = some b := File.View.LawfulOps.byte?_in x.1 i (by
        change i < x.1.logicalLen
        rw [x.2.1]
        exact hi)
      cases hb : x.1.byte? i with
      | none =>
          rcases hxIn with ⟨b, hb'⟩
          rw [hb] at hb'
          contradiction
      | some b => rfl
    have hysome : y.1.byte? i = some (byte y idx) := by
      unfold byte
      have hyIn : ∃ b, y.1.byte? i = some b := File.View.LawfulOps.byte?_in y.1 i (by
        change i < y.1.logicalLen
        rw [y.2.1]
        exact hi)
      cases hb : y.1.byte? i with
      | none =>
          rcases hyIn with ⟨b, hb'⟩
          rw [hb] at hb'
          contradiction
      | some b => rfl
    calc
      x.1.toList[i]? = x.1.byte? i := (Store.byte?_eq_toList x.1 i).symm
      _ = some (byte x idx) := hxsome
      _ = some (byte y idx) := by rw [h idx]
      _ = y.1.byte? i := hysome.symm
      _ = y.1.toList[i]? := Store.byte?_eq_toList y.1 i
  · have hxn : x.1.toList.length ≤ i := by rw [toList_length x]; exact Nat.le_of_not_gt hi
    have hyn : y.1.toList.length ≤ i := by rw [toList_length y]; exact Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hxn, List.getElem?_eq_none hyn]

end CanonicalFixed

/-- The fixed-geometry category object for canonical page-tree stores of length `n`. -/
def canonicalFixedBytes (n : Nat) : ObservableBytes.FixedBytes n where
  Carrier := CanonicalFixed n
  byte := CanonicalFixed.byte

/-- Canonical fixed page-tree stores are terminal among fixed-width byte implementations. -/
def canonicalFixed_canonical {n : Nat} :
    ObservableBytes.FixedBytes.Canonical (canonicalFixedBytes n) where
  repr := CanonicalFixed.ofFn
  byte_repr := CanonicalFixed.byte_ofFn
  ext := CanonicalFixed.ext

/-- Terminality for the checked normal form of `n`-byte page-tree stores.  The important concrete
cases are `n = 512` and `n = 4096`; equality is equality of canonical `Store.ofList` terms. -/
theorem canonicalFixed_isTerminal {n : Nat} (A : ObservableBytes.FixedBytes n) :
    ∃! _f : A ⟶ canonicalFixedBytes n, True :=
  ObservableBytes.FixedBytes.canonical_isTerminal canonicalFixed_canonical A

/-- The 512-byte canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed512_isTerminal (A : ObservableBytes.FixedBytes 512) :
    ∃! _f : A ⟶ canonicalFixedBytes 512, True :=
  canonicalFixed_isTerminal A

/-- The 4 KiB canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed4096_isTerminal (A : ObservableBytes.FixedBytes 4096) :
    ∃! _f : A ⟶ canonicalFixedBytes 4096, True :=
  canonicalFixed_isTerminal A

/-- View morphism from page-tree stores to the canonical `Bytes` view.  Header and endian readers
should use this `File.View.Ops` path rather than duplicate page-tree-specific decoders. -/
def toBytesViewHom : File.View.Hom Store Bytes where
  map store := Bytes.ofList store.toList
  extent_eq store := by
    change (Bytes.ofList store.toList).length = store.logicalLen
    rw [Bytes.length_ofList]
    unfold Store.toList
    have h := Silmaril.KBytes.length_toList store.bytes store.wf
    rw [store.len_eq] at h
    exact h
  byte_eq store i := by
    change (Bytes.ofList store.toList).toList[i]? = store.byte? i
    rw [Bytes.toList_ofList, Store.byte?_eq_toList]

/-- SQLite header reads transport from the actual page-tree store to the canonical byte view. -/
theorem headerRead_snapshotBytes (store : Store) :
    File.Header.read? (observableBytes.snapshotBytes store) = File.Header.read? store := by
  rw [snapshotBytes_eq_ofList]
  exact File.Header.read?_hom toBytesViewHom store

/-- The backend big-endian reader agrees with the derived `File.View.Ops` reader on exact
in-bounds windows.  Outside this hypothesis, the backend keeps its stricter exact-bounds API. -/
theorem readBE?_eq_view_readBE?_of_le (store : Store) {offset width : Nat}
    (h : offset + width ≤ store.logicalLen) :
    store.readBE? offset width = File.View.readBE? store offset width := by
  unfold Store.readBE?
  simp [h, File.View.readBE?]
  rfl

/-- Convert an exact `KBytesPage` into the page-tree store without changing its underlying kernel
byte tree.  This connects the existing 512-byte fixed-page inventory to the observable store API. -/
def ofKBytesPage {n : Nat} (page : Silmaril.KBytesPage n) : Store where
  bytes := page.bytes
  wf := page.bytes_wf
  logicalLen := n
  len_eq := page.bytes_len

@[simp] theorem logicalLen_ofKBytesPage {n : Nat} (page : Silmaril.KBytesPage n) :
    (ofKBytesPage page).logicalLen = n := rfl

@[simp] theorem byte?_ofKBytesPage {n : Nat} (page : Silmaril.KBytesPage n) (i : Fin n) :
    (ofKBytesPage page).byte? i.val = some (Silmaril.PageLike.get page i) := by
  show (if i.val < n then page.bytes.get? i.val else none) =
    some (UInt8.ofNat (page.bytes.byte i.val))
  have hidx : i.val < page.bytes.len := by
    rw [page.bytes_len]
    exact i.isLt
  simp [i.isLt, Silmaril.KBytes.get?, hidx]

/-- Canonicalize a 4096-byte `StoragePage` into the actual page-tree store, repacking its byte
view into eight 512-byte page-tree chunks via `Store.ofList`. -/
def ofStoragePage {P : Type} [Silmaril.StoragePage P] (page : P) : Store :=
  Store.ofList (Silmaril.StoragePage.toListLE page)

@[simp] theorem logicalLen_ofStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) :
    (ofStoragePage page).logicalLen = 4096 := by
  simp [ofStoragePage, Silmaril.LawfulStoragePage.length_toListLE]

/-- Canonicalizing a 4096-byte storage page to a page-tree store preserves its byte view under the
terminal `Bytes` snapshot. -/
theorem snapshotBytes_ofStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) :
    observableBytes.snapshotBytes (ofStoragePage page) =
      Bytes.ofList (Silmaril.StoragePage.toListLE page) := by
  simp [ofStoragePage]

/-- Lookup through the 4096-byte storage-page-to-page-tree conversion agrees with the storage-page
byte operation. -/
theorem byte?_ofStoragePage {P : Type} [Silmaril.StoragePage P] [Silmaril.LawfulStoragePage P]
    (page : P) (i : Fin 4096) :
    (ofStoragePage page).byte? i.val = some (Silmaril.StoragePage.getByte page i) := by
  unfold ofStoragePage
  rw [Store.byte?_ofList]
  have hlt : i.val < (Silmaril.StoragePage.toListLE page).length := by
    rw [Silmaril.LawfulStoragePage.length_toListLE]
    exact i.isLt
  rw [List.getElem?_eq_getElem hlt, Silmaril.StoragePage.getElem_toListLE page i.val hlt]

/-- A storage page as a fixed-width byte implementation.  Its terminality is not claimed unless a
representation-specific equality extensionality/canonicality proof is supplied by the owner. -/
def storagePageFixedBytes (P : Type) [Silmaril.StoragePage P] : ObservableBytes.FixedBytes 4096 where
  Carrier := P
  byte page i := Silmaril.StoragePage.getByte page i

/-- Canonical fixed-store representative of any lawful 4096-byte storage page. -/
def canonicalFixedOfStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) : CanonicalFixed 4096 :=
  ⟨ofStoragePage page, logicalLen_ofStoragePage page, by simp [ofStoragePage]⟩

/-- Canonical fixed-store representative of any `KBytesPage n`, obtained by repacking its fixed
`PageLike` byte observation.  For `n = 512` this is the checked bridge from the existing 512-byte
kernel page inventory to the canonical 512-byte page-tree normal form. -/
def canonicalFixedOfKBytesPage {n : Nat} (page : Silmaril.KBytesPage n) : CanonicalFixed n :=
  CanonicalFixed.ofFn (fun i => Silmaril.PageLike.get page i)

/-- Header reads of a storage page and its canonical page-tree-store representative use the same
`File.View.Ops` reader. -/
theorem headerRead_ofStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) :
    File.Header.read? (ofStoragePage page) =
      File.Header.read? (Bytes.ofList (Silmaril.StoragePage.toListLE page)) := by
  have h := File.Header.read?_hom toBytesViewHom (ofStoragePage page)
  change File.Header.read? (Bytes.ofList (ofStoragePage page).toList) =
    File.Header.read? (ofStoragePage page) at h
  symm
  simpa [ofStoragePage] using h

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
