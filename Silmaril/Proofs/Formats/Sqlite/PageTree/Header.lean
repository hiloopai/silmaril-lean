module

public import Silmaril.Formats.Sqlite.PageTree.ChunkPage
public import Silmaril.Formats.Sqlite.PageTree.Ops

/-! Byte correspondence of the full views, including out-of-bounds reads. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.PageTree.Header

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.PageTree

theorem chunkPage_byte_eq (page : Silmaril.ChunkPage) (i : Nat) :
    File.View.Ops.byte? (StoreView.ofStore (Store.ofChunkPage page)) i =
      File.View.Ops.byte? (StoragePageView.ofPage page) i := by
  change StoreView.byte? _ i = StoragePageView.byte? _ i
  have hlen : (Store.ofChunkPage page).logicalLen = 4096 := rfl
  by_cases h : i < 4096
  · simpa [StoreView.byte?, StoreView.ofStore, StoragePageView.byte?,
      StoragePageView.ofPage, Silmaril.StoragePage.getByte, hlen, h] using
      Store.byte?_ofChunkPage page ⟨i, h⟩
  · simp [StoreView.byte?, StoreView.ofStore, StoragePageView.byte?,
      StoragePageView.ofPage, hlen, h]

end Silmaril.Proofs.Formats.Sqlite.PageTree.Header
