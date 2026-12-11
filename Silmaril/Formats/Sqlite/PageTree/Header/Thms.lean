module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.PageTree.ChunkPage
public import Silmaril.Formats.Sqlite.PageTree.Ops
import Silmaril.Proofs.Formats.Sqlite.PageTree.Header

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
  by_cases h : offset < store.logicalLen <;> simp [StoreView.byte?, ofStore, Store.byte?, h]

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
  simp only [Store.readBE?, File.View.readBE?, h, ↓reduceIte, byte?_ofStore]

end StoreView

namespace StoragePageView

variable {P : Type} [Silmaril.StoragePage P]

/-- A lawful 4096-byte storage-page view agrees with the storage-page byte operation. -/
theorem byte?_eq_getByte [Silmaril.LawfulStoragePage P]
    (view : StoragePageView P) {offset : Nat} (h : offset < view.length) :
    File.View.byte? view offset =
      some (Silmaril.StoragePage.getByte view.page ⟨view.start + offset, by have := view.bounded; omega⟩) := by
  exact dite_eq_left h

/-- Full lawful 4096-byte storage-page views expose each fixed byte position. -/
theorem byte?_ofPage [Silmaril.LawfulStoragePage P] (page : P) (i : Fin 4096) :
    File.View.byte? (ofPage page) i.val = some (Silmaril.StoragePage.getByte page i) := by
  simpa [ofPage] using byte?_eq_getByte (ofPage page) (offset := i.val) i.isLt

/-- Full lawful 4096-byte storage-page views reject offsets outside the page. -/
theorem byte?_ofPage_out [Silmaril.LawfulStoragePage P] (page : P) {offset : Nat}
    (h : 4096 ≤ offset) : File.View.byte? (ofPage page) offset = none := by
  exact dite_eq_right (Nat.not_lt_of_ge h)

end StoragePageView

/-- The direct eight-sector `Store.ofChunkPage` view and the existing `StoragePageView ChunkPage`
view have the same production header observation.  The byte equality premise is exactly the
backend theorem `Store.byte?_ofChunkPage`; no byte-list materialization or second view adapter is
used. -/
theorem headerRead?_ofChunkPage_storeView_eq_storagePageView (page : Silmaril.ChunkPage) :
    File.Header.read? (StoreView.ofStore (Store.ofChunkPage page)) =
      File.Header.read? (StoragePageView.ofPage page) := by
  exact Observation.ViewHom.headerRead?_eq_of_byte _ _ rfl
    (Silmaril.Proofs.Formats.Sqlite.PageTree.Header.chunkPage_byte_eq page)

end Silmaril.Formats.Sqlite.PageTree
