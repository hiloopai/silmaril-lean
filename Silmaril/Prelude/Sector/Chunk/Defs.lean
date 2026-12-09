module

public import Silmaril.Prelude.Sector.Page.Defs

/-! # BLAKE3 chunks: the 1024-byte name

`Blake3Chunk` is the 1024 input bytes of one BLAKE3 chunk, as two `Sector`s in stream order. It is
`Blake3Page` under the name that keeps sizes apart: a **chunk** is 1024 bytes, a **storage page**
(`Silmaril.StoragePage`) is 4096 bytes. `Blake3Page` and its modules stay as they are; every
`Blake3Page` operation and theorem applies to `Blake3Chunk` (for example `c.toListLE`,
`Blake3Page.getByte_eq`).

A `Blake3Chunk` carries no chunk index (BLAKE3 counter). The hashing views
(`Silmaril.Crypto.Blake3.chunkAt 1024 first bytes`) pair an index with the chunk's bytes; those
bytes are `Blake3Chunk.toListLE`.
-/

@[expose] public section

namespace Silmaril

/-- The 1024 input bytes of one BLAKE3 chunk: `Blake3Page` under its chunk name. -/
abbrev Blake3Chunk := Blake3Page

/-- The chunk with little-endian bytes `bs`, for `bs` of 1024 bytes
(`Blake3Chunk.toListLE_ofListLE`); other lengths are truncated or zero-extended through the
number. -/
def Blake3Chunk.ofListLE (bs : List UInt8) : Blake3Chunk := Blake3Page.ofNatWrap (KBytes.leVal bs)

end Silmaril
