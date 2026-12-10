module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.PageTree.Ops

/-!
# SQLite header transport over page-tree views

This file contains only proof glue.  The bounded/no-copy view adapters are the backend-owned
`StoreView` and `StoragePageView` from `Silmaril.Formats.Sqlite.PageTree.Ops`; the generic reader
is the production `File.Header.read?` from the File API.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats
open Silmaril.Formats.Sqlite.File

namespace StoreView

private theorem bytesOfList_get? (bytes : List UInt8) (offset : Nat) :
    (Bytes.ofList bytes).data[offset]? = bytes[offset]? := by
  change bytes.toByteArray.data[offset]? = bytes[offset]?
  rw [List.data_toByteArray, List.getElem?_toArray]

/-- The concrete `File.View` with the same bounds as a `StoreView`, used only as a comparison
view for transport. -/
def toFileView (view : StoreView) : File.View :=
  { source := Bytes.ofList view.store.toList
    start := view.start
    length := view.length
    bounded := by
      have hlen : (Bytes.ofList view.store.toList).length = view.store.logicalLen := by
        rw [Bytes.length_ofList]
        unfold Store.toList
        have h := Silmaril.KBytes.length_toList view.store.bytes view.store.wf
        rw [view.store.len_eq] at h
        exact h
      exact Nat.le_trans view.bounded (Nat.le_of_eq hlen.symm) }

/-- `StoreView.toFileView` preserves exactly extent and byte observations. -/
def toFileViewHom : Observation.ViewHom StoreView File.View where
  map := toFileView
  extent_eq := by
    intro view
    cases view
    rfl
  byte_eq := by
    intro view offset
    change File.View.get? (toFileView view) offset = StoreView.byte? view offset
    unfold toFileView File.View.get? StoreView.byte?
    by_cases h : offset < view.length
    · rw [ite_eq_left h, ite_eq_left h]
      rw [bytesOfList_get?, Store.byte?_eq_toList]
    · rw [ite_eq_right h, ite_eq_right h]

/-- The production `File.Header.read?` result is unchanged by moving from a backend `StoreView` to
its concrete `File.View` with the same byte observations.  This is the single backend
instantiation of the general observation-theory `ViewHom.headerRead?` theorem. -/
theorem headerRead?_toFileView (view : StoreView) :
    File.Header.read? (toFileView view) = File.Header.read? view := by
  simpa [toFileViewHom] using Observation.ViewHom.headerRead? toFileViewHom view

/-- For full-store views, backend big-endian reads agree with the production generic view reader on
exact in-bounds windows. -/
theorem storeReadBE?_eq_viewReadBE?_of_le (store : Store) {offset width : Nat}
    (h : offset + width ≤ store.logicalLen) :
    store.readBE? offset width = File.View.readBE? (ofStore store) offset width := by
  have hbyte : ∀ i, File.View.Ops.byte? (ofStore store) i = store.byte? i := by
    intro i
    change StoreView.byte? (ofStore store) i = store.byte? i
    unfold StoreView.byte? StoreView.ofStore
    by_cases hi : i < store.logicalLen
    · simp [hi]
    · simp [hi, Store.byte?]
  unfold Store.readBE?
  simp [h, File.View.readBE?, File.View.byte?, hbyte]

end StoreView

namespace StoragePageView

variable {P : Type} [Silmaril.StoragePage P]

/-- A lawful 4096-byte storage-page view agrees with the storage-page byte operation. -/
theorem byte?_eq_getByte [Silmaril.LawfulStoragePage P]
    (view : StoragePageView P) {offset : Nat} (h : offset < view.length) :
    File.View.byte? view offset =
      some (Silmaril.StoragePage.getByte view.page ⟨view.start + offset, by have := view.bounded; omega⟩) := by
  change (if h' : offset < view.length then
      some (Silmaril.StoragePage.getByte view.page ⟨view.start + offset, by have := view.bounded; omega⟩)
    else none) =
      some (Silmaril.StoragePage.getByte view.page ⟨view.start + offset, by have := view.bounded; omega⟩)
  simp [h]

/-- Full lawful 4096-byte storage-page views expose each fixed byte position. -/
theorem byte?_ofPage [Silmaril.LawfulStoragePage P] (page : P) (i : Fin 4096) :
    File.View.byte? (ofPage page) i.val = some (Silmaril.StoragePage.getByte page i) := by
  unfold ofPage
  simpa using (byte?_eq_getByte (P := P)
    ({ page := page, start := 0, length := 4096, bounded := by omega } : StoragePageView P)
    (offset := i.val) i.isLt)

end StoragePageView

end Silmaril.Formats.Sqlite.PageTree
