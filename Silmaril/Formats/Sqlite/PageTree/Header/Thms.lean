module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms

/-!
# SQLite header reads over page-tree stores

This is a thin proof bridge between the generic `File.View.Ops` API from the SQLite file layer
and the existing `PageTree.Store` backend.  It does not introduce another reader: `File.Header.read?`
is the reader, and the view below observes the real `Store.byte?`/`Store.logicalLen` backend.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats

/-- A bounded SQLite file view over a page-tree `Store`.  Subviews adjust bounds over the same
store; canonicalization remains the backend's `Store.ofList` path when constructing stores. -/
structure TreeView where
  store : Store
  start : Nat
  length : Nat
  bounded : start + length ≤ store.logicalLen

namespace TreeView

/-- Full-file view of a page-tree store. -/
def full (store : Store) : TreeView :=
  ⟨store, 0, store.logicalLen, by omega⟩

/-- Byte lookup within a bounded tree view. -/
def byte? (view : TreeView) (offset : Nat) : Option UInt8 :=
  if offset < view.length then view.store.byte? (view.start + offset) else none

/-- Bounded subview over the same store. -/
def sub? (view : TreeView) (offset count : Nat) : Option TreeView :=
  if h : offset + count ≤ view.length then
    some ⟨view.store, view.start + offset, count, by have := view.bounded; omega⟩
  else none

/-- View the existing page-tree store through the stable SQLite `File.View.Ops` interface. -/
instance instFileViewOps : File.View.Ops TreeView where
  extent view := view.length
  byte? := byte?
  sub? := sub?

/-- Header reads transport across two views with identical extent and byte observations. -/
theorem headerRead?_eq_of_byte {V W : Type} [File.View.Ops V] [File.View.Ops W]
    (v : V) (w : W)
    (hExtent : File.View.Ops.extent v = File.View.Ops.extent w)
    (hByte : ∀ i, File.View.Ops.byte? v i = File.View.Ops.byte? w i) :
    File.Header.read? v = File.Header.read? w := by
  unfold File.Header.read? File.View.readBE? File.View.byte? File.View.extent
  rw [hExtent]
  simp [hByte]

/-- The concrete `File.View` over a freshly packed byte list observes the same optional bytes as
the list model. -/
@[simp] theorem fileViewOfList_byte? (bytes : List UInt8) (offset : Nat) :
    File.View.byte? (File.View.ofBytes (Bytes.ofList bytes)) offset = bytes[offset]? := by
  unfold File.View.byte? File.View.Ops.byte? File.View.instOpsView File.View.ofBytes File.View.get?
  simp only [Bytes.ofList]
  have hlen : ({ data := bytes.toByteArray } : Bytes).length = bytes.length := by simp [Bytes.length]
  by_cases h : offset < bytes.length
  · rw [ite_eq_left (by simpa [hlen])]
    change bytes.toByteArray.data[0 + offset]? = bytes[offset]?
    rw [List.data_toByteArray, Nat.zero_add, List.getElem?_toArray]
  · rw [ite_eq_right (by simpa [hlen] using h), List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Full tree views observe exactly the store bytes. -/
@[simp] theorem byte?_full (store : Store) (offset : Nat) :
    File.View.byte? (full store) offset = store.byte? offset := by
  unfold File.View.byte? File.View.Ops.byte? instFileViewOps byte? full
  by_cases h : offset < store.logicalLen
  · simp [h]
  · simp [h, Store.byte?]

/-- Generic SQLite header reading over a full page-tree view is exactly compatibility header
parsing of the store's flattened bytes. -/
theorem headerRead?_full_eq_parseHeader?_toList (store : Store) :
    File.Header.read? (full store) = File.parseHeader? (Bytes.ofList store.toList) := by
  rw [File.parseHeader?_eq_read?_ofBytes]
  apply headerRead?_eq_of_byte
  · change (full store).length = (File.View.ofBytes (Bytes.ofList store.toList)).length
    simp [full, File.View.ofBytes]
    unfold Store.toList
    have h := Silmaril.KBytes.length_toList store.bytes store.wf
    rw [store.len_eq] at h
    exact h.symm
  · intro offset
    change File.View.byte? (full store) offset =
      File.View.byte? (File.View.ofBytes (Bytes.ofList store.toList)) offset
    rw [byte?_full, fileViewOfList_byte?, Store.byte?_eq_toList]

/-- Header reading after canonical page-tree construction from a list agrees with the existing
byte-string parser. -/
@[simp] theorem headerRead?_ofList (bytes : List UInt8) :
    File.Header.read? (full (Store.ofList bytes)) = File.parseHeader? (Bytes.ofList bytes) := by
  rw [headerRead?_full_eq_parseHeader?_toList]
  simp

/-- Header reading after canonical page-tree construction from `Bytes` agrees with the existing
byte-string parser. -/
@[simp] theorem headerRead?_ofBytes (bytes : Bytes) :
    File.Header.read? (full (Store.ofBytes bytes)) = File.parseHeader? bytes := by
  rw [Store.ofBytes, headerRead?_ofList, Bytes.ofList_toList]

/-- The backend big-endian store reader agrees with the generic view reader on in-bounds windows;
`File.Header.read?` uses the generic reader. -/
theorem storeReadBE?_eq_viewReadBE?_of_le (store : Store) {offset width : Nat}
    (h : offset + width ≤ store.logicalLen) :
    store.readBE? offset width = File.View.readBE? (full store) offset width := by
  unfold Store.readBE?
  simp [h, File.View.readBE?]

/-- Canonical page-tree view of a lawful 4096-byte storage page. -/
def ofStoragePage {P : Type} [Silmaril.StoragePage P] (page : P) : TreeView :=
  full (Store.ofList (Silmaril.StoragePage.toListLE page))

/-- The page-tree view of a lawful 4096-byte storage page agrees with the storage-page byte
operation. -/
theorem byte?_ofStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) (i : Fin 4096) :
    File.View.byte? (ofStoragePage page) i.val = some (Silmaril.StoragePage.getByte page i) := by
  unfold ofStoragePage
  rw [byte?_full, Store.byte?_ofList]
  exact Silmaril.LawfulStoragePage.getElem?_toListLE page i

/-- Header reading of a lawful 4096-byte storage page through the page-tree backend agrees with
header parsing of that storage page's byte view. -/
theorem headerRead?_ofStoragePage {P : Type} [Silmaril.StoragePage P]
    [Silmaril.LawfulStoragePage P] (page : P) :
    File.Header.read? (ofStoragePage page) =
      File.parseHeader? (Bytes.ofList (Silmaril.StoragePage.toListLE page)) := by
  unfold ofStoragePage
  exact headerRead?_ofList (Silmaril.StoragePage.toListLE page)

/-- Concrete comparison with the existing 4096-byte `ChunkPage` representation. -/
theorem byte?_ofChunkPage (page : Silmaril.ChunkPage) (i : Fin 4096) :
    File.View.byte? (ofStoragePage page) i.val = some (page.getByte i) :=
  byte?_ofStoragePage page i

/-- Header reading of the concrete 4096-byte `ChunkPage` representation through the page-tree
backend agrees with byte-string header parsing of the same `ChunkPage` bytes. -/
theorem headerRead?_ofChunkPage (page : Silmaril.ChunkPage) :
    File.Header.read? (ofStoragePage page) = File.parseHeader? (Bytes.ofList page.toListLE) :=
  headerRead?_ofStoragePage page

end TreeView

end Silmaril.Formats.Sqlite.PageTree
