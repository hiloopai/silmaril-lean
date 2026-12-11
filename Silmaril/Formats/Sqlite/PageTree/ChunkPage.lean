module

public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Prelude.Sector.ChunkPage.Thms

/-!
# `ChunkPage` as eight canonical 512-byte `PageTree` chunks

`ChunkPage` is the existing 4096-byte storage page representation: four 1024-byte
chunks, equivalently eight 512-byte sectors.  This module builds the matching
`PageTree.Store` directly from those eight sector `Nat` leaves, so no byte list
or `ByteArray` materialization is required.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

namespace Store

/-- Build a canonical 512-byte-chunk store from one existing 4096-byte `ChunkPage`.

The eight leaves are the page sectors in stream order. -/
def ofChunkPage (p : ChunkPage) : Store :=
  let tree := KBytes.ofChunks chunkSize 4096 [
    p.c0.first.val, p.c0.second.val, p.c1.first.val, p.c1.second.val,
    p.c2.first.val, p.c2.second.val, p.c3.first.val, p.c3.second.val]
  have hlen : tree.len = 4096 := by
    simp [tree, chunkSize, KBytes.ofChunks, KBytes.ofChunksAux, KBytes.chain, KBytes.leftLeaves,
      KBytes.len]
  ⟨tree, KBytes.wf_ofChunks chunkSize 4096 _, 4096, hlen⟩

/-- The store made from a `ChunkPage` has exactly that page's stream-order bytes. -/
@[simp] theorem toList_ofChunkPage (p : ChunkPage) :
    (ofChunkPage p).toList = p.toListLE := by
  cases p
  simp [ofChunkPage, Store.toList, ChunkPage.toListLE, Blake3Page.toListLE, Sector.toListLE,
    chunkSize, KBytes.ofChunks, KBytes.ofChunksAux, KBytes.chain, KBytes.leftLeaves,
    KBytes.toList]

/-- Byte lookup through the eight 512-byte chunks agrees with `ChunkPage` byte lookup. -/
theorem byte?_ofChunkPage (p : ChunkPage) (i : Fin 4096) :
    (ofChunkPage p).byte? i.val = some (p.getByte i) := by
  rw [Store.byte?_eq_toList]
  simp [toList_ofChunkPage, ChunkPage.getElem?_toListLE]

end Store

end Silmaril.Formats.Sqlite.PageTree
