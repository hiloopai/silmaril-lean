module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
public import Silmaril.Prelude.Sector.ChunkPage.Thms

/-! # `ChunkPage` as paged bytes and as four BLAKE3 chunks

This module joins the two in-flight interfaces:

* `ByteView ChunkPage 4096` (`Silmaril.Prelude.Paged`): the bytes are `ChunkPage.toListLE`, and the
  laws are `ChunkPage.length_toListLE`, `toListLE_ofListLE` and `ofListLE_toListLE`.
* `ChunkView ChunkPage 4096` (`Silmaril.Crypto.Blake3.Page.Paged`): chunk `j < 4` is the field
  `c j`. It is a projection, so extracting a chunk for hashing does no byte work.

With them, `PagedBytes ChunkPage` is a file as a logical size over 4 KiB storage pages, and
`PagedBytes.blake3HashSwar_eq` hashes it. The `ByteView` instance belongs in `Prelude` next to
`ChunkPage` once `Silmaril.Prelude.Paged` is on `main`. The `ChunkView` instance stays in `Crypto`.
-/

@[expose] public section

namespace Silmaril

instance ChunkPage.byteView : ByteView ChunkPage 4096 where
  bytes := ChunkPage.toListLE
  ofBytes := ChunkPage.ofListLE
  width_pos := by decide
  length_bytes := ChunkPage.length_toListLE
  bytes_ofBytes := ChunkPage.toListLE_ofListLE
  ofBytes_bytes := ChunkPage.ofListLE_toListLE

/-- Chunk `j` of a storage page, for `j < 4` (the last field otherwise). -/
def ChunkPage.chunkAt (p : ChunkPage) : Nat → Blake3Chunk
  | 0 => p.c0
  | 1 => p.c1
  | 2 => p.c2
  | _ => p.c3

instance ChunkPage.chunkView : Crypto.Blake3.ChunkView ChunkPage 4096 where
  count := 4
  chunk := ChunkPage.chunkAt
  width_eq := rfl
  bytes_eq p := by
    simp [ByteView.bytes, ChunkPage.toListLE, ChunkPage.chunkAt, List.range_succ]

end Silmaril
