module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.PageTree.ChunkPage
public import Silmaril.Formats.Sqlite.PageTree.Ops

/-!
# SQLite header transport over page-tree views

This file contains only proof glue.  The bounded/no-copy view adapters are the backend-owned
`StoreView` and `StoragePageView` from `Silmaril.Formats.Sqlite.PageTree.Ops`; the generic reader
is the production `File.Header.read?` from the File API.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite.File

namespace StoreView

/-- A full `StoreView` observes exactly the underlying store bytes. -/
theorem byte?_ofStore_raw (store : Store) (offset : Nat) :
    StoreView.byte? (ofStore store) offset = store.byte? offset := by
  unfold StoreView.byte? StoreView.ofStore
  by_cases h : offset < store.logicalLen
  · simp [h]
  · simp [h, Store.byte?]

/-- A full `StoreView` observes exactly the underlying store bytes through production `View.Ops`. -/
theorem byte?_ofStore (store : Store) (offset : Nat) :
    File.View.byte? (ofStore store) offset = store.byte? offset := by
  change StoreView.byte? (ofStore store) offset = store.byte? offset
  exact byte?_ofStore_raw store offset

/-- For full-store views, backend big-endian reads agree with the production generic view reader on
exact in-bounds windows. -/
theorem storeReadBE?_eq_viewReadBE?_of_le (store : Store) {offset width : Nat}
    (h : offset + width ≤ store.logicalLen) :
    store.readBE? offset width = File.View.readBE? (ofStore store) offset width := by
  unfold Store.readBE? File.View.readBE?
  change (if offset + width ≤ store.logicalLen then
      List.foldlM (fun acc i => do
        pure (acc * 256 + (← store.byte? (offset + i)).toNat)) 0 (List.range width)
    else none) =
      List.foldlM (fun acc i => do
        pure (acc * 256 + (← StoreView.byte? (StoreView.ofStore store) (offset + i)).toNat)) 0
        (List.range width)
  simp [h, byte?_ofStore_raw]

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

/-- Full lawful 4096-byte storage-page views reject offsets outside the page. -/
theorem byte?_ofPage_out [Silmaril.LawfulStoragePage P] (page : P) {offset : Nat}
    (h : 4096 ≤ offset) : File.View.byte? (ofPage page) offset = none := by
  unfold File.View.byte? File.View.Ops.byte? StoragePageView.instViewOps StoragePageView.ofPage
    StoragePageView.byte?
  simp [Nat.not_lt_of_ge h]

end StoragePageView

/-- The direct eight-sector `Store.ofChunkPage` view and the existing `StoragePageView ChunkPage`
view have the same production header observation.  The byte equality premise is exactly the
backend theorem `Store.byte?_ofChunkPage`; no byte-list materialization or second view adapter is
used. -/
theorem headerRead?_ofChunkPage_storeView_eq_storagePageView (page : Silmaril.ChunkPage) :
    File.Header.read? (StoreView.ofStore (Store.ofChunkPage page)) =
      File.Header.read? (StoragePageView.ofPage page) := by
  apply Observation.ViewHom.headerRead?_eq_of_byte
  · rfl
  · intro offset
    by_cases h : offset < 4096
    · let i : Fin 4096 := ⟨offset, h⟩
      calc
        File.View.Ops.byte? (StoreView.ofStore (Store.ofChunkPage page)) offset
            = (Store.ofChunkPage page).byte? offset := by
              exact StoreView.byte?_ofStore (Store.ofChunkPage page) offset
        _ = some (Silmaril.StoragePage.getByte page i) := by
              simpa [Silmaril.StoragePage.getByte] using Store.byte?_ofChunkPage page i
        _ = File.View.Ops.byte? (StoragePageView.ofPage page) offset := by
              change some (Silmaril.StoragePage.getByte page i) =
                File.View.byte? (StoragePageView.ofPage page) offset
              rw [StoragePageView.byte?_ofPage page i]
    · have hout : 4096 ≤ offset := Nat.le_of_not_gt h
      calc
        File.View.Ops.byte? (StoreView.ofStore (Store.ofChunkPage page)) offset
            = (Store.ofChunkPage page).byte? offset := by
              exact StoreView.byte?_ofStore (Store.ofChunkPage page) offset
        _ = none := by
              unfold Store.byte?
              have hlen : (Store.ofChunkPage page).logicalLen = 4096 := rfl
              simp [hlen, Nat.not_lt_of_ge hout]
        _ = File.View.Ops.byte? (StoragePageView.ofPage page) offset := by
              change none = File.View.byte? (StoragePageView.ofPage page) offset
              rw [StoragePageView.byte?_ofPage_out page hout]

end Silmaril.Formats.Sqlite.PageTree
