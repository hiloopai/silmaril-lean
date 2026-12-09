module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
public import Silmaril.Prelude.Sector.ChunkPage.Thms

/-! # 4 KiB `ChunkPage`s as BLAKE3 paged input

The bridge from the 4096-byte storage page `Silmaril.ChunkPage` (four `Blake3Chunk`s, eight
`Sector`s) to the paged BLAKE3 views of `Silmaril.Crypto.Blake3.Page.Paged`:

* `ChunkPage.byteView : ByteView ChunkPage 4096`: the page's bytes are `ChunkPage.toListLE`
  (stream order), and `ChunkPage.ofListLE` reads 4096 bytes back. `ChunkPage` is extensional, so
  both round trips hold (`ChunkPage.toListLE_ofListLE`, `ChunkPage.ofListLE_toListLE`).
* `ChunkPage.chunkView : ChunkView ChunkPage 4096` with `count = 4`: chunk `j` is the field
  `ChunkPage.chunk j`, so `PagedBytes.blake3Chunks` takes the four chunks of each page without
  re-reading bytes.

With these, `PagedBytes ChunkPage` is a byte string as a logical size and `⌈size / 4096⌉` pages,
and `PagedBytes.blake3HashSwar` hashes it; the generic theorem `PagedBytes.blake3HashSwar_eq`
applies. Padding-only chunks at the end of the last page are not hashed.

**Non-canonical pages.** `Silmaril.Machine.Page.Page 12` and other `StoragePage`s without
extensionality get no `ByteView`: they cannot satisfy `ofBytes_bytes`. They enter through bytes,
`StoragePage.convert ChunkPage`, which depends only on the byte view
(`ChunkPage.convert_eq_of_equiv` in `Thms`).

This module lives in the consuming layer (Crypto): the storage modules in `Silmaril.Prelude` do not
import Crypto. Theorems are in `Silmaril.Crypto.Blake3.Page.ChunkPage.Thms`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

/-- A 4096-byte `ChunkPage` as its bytes in stream order. -/
instance ChunkPage.byteView : ByteView ChunkPage 4096 where
  bytes := ChunkPage.toListLE
  ofBytes := ChunkPage.ofListLE
  width_pos := by decide
  length_bytes := ChunkPage.length_toListLE
  bytes_ofBytes := ChunkPage.toListLE_ofListLE
  ofBytes_bytes := ChunkPage.ofListLE_toListLE

/-- Chunk `j` of a `ChunkPage` (`j < 4`; larger `j` read chunk `j % 4`, and are never used). -/
def ChunkPage.chunkAt (p : ChunkPage) (j : Nat) : Blake3Chunk :=
  p.chunk ⟨j % 4, Nat.mod_lt _ (by decide)⟩

/-- A `ChunkPage` is four BLAKE3 chunks in stream order. -/
instance ChunkPage.chunkView : Crypto.Blake3.ChunkView ChunkPage 4096 where
  count := 4
  chunk := ChunkPage.chunkAt
  width_eq := rfl
  bytes_eq p := by
    simp [ByteView.bytes, ChunkPage.toListLE, ChunkPage.chunkAt, ChunkPage.chunk, List.range_succ]

end Silmaril
