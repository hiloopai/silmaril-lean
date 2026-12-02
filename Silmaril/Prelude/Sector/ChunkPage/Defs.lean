module

public import Silmaril.Prelude.Sector.Storage.Defs

/-! # Storage pages as four BLAKE3 chunks (eight sectors)

`ChunkPage` stores a 4096-byte storage page as its four 1024-byte BLAKE3 chunks `c0 … c3`, in
stream order; each chunk is two 512-byte `Sector`s, so the page is eight bounded numbers below
`2 ^ 4096` and never one 32768-bit number. Byte `i` is byte `i % 1024` of chunk `i / 1024`, and
within a chunk the order is little-endian (`Blake3Page.getByte_eq`).

`chunk` is a field projection: extracting a chunk for hashing does no byte work. Byte access and
update divide the index once and then act on one 8192-bit chunk number.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

/-- A 4096-byte storage page as four BLAKE3 chunks in stream order. -/
structure ChunkPage where
  c0 : Blake3Chunk
  c1 : Blake3Chunk
  c2 : Blake3Chunk
  c3 : Blake3Chunk
  deriving DecidableEq

namespace ChunkPage

/-- Chunk `q`. -/
def chunk (p : ChunkPage) : Fin 4 → Blake3Chunk
  | ⟨0, _⟩ => p.c0
  | ⟨1, _⟩ => p.c1
  | ⟨2, _⟩ => p.c2
  | ⟨_ + 3, _⟩ => p.c3

/-- `p` with chunk `q` replaced by `c`. -/
def setChunk (p : ChunkPage) : Fin 4 → Blake3Chunk → ChunkPage
  | ⟨0, _⟩, c => { p with c0 := c }
  | ⟨1, _⟩, c => { p with c1 := c }
  | ⟨2, _⟩, c => { p with c2 := c }
  | ⟨_ + 3, _⟩, c => { p with c3 := c }

/-- Sector `k : Fin 8` (bytes `[512 k, 512 k + 512)`). -/
def sector (p : ChunkPage) (k : Fin 8) : Sector :=
  let c := p.chunk ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then c.first else c.second

/-- The chunk holding byte `i`. -/
def chunkIndex (i : Fin 4096) : Fin 4 := ⟨i.val / 1024, by omega⟩

/-- The position of byte `i` within its chunk. -/
def chunkOffset (i : Fin 4096) : Fin 1024 := ⟨i.val % 1024, Nat.mod_lt _ (by decide)⟩

def getByte (p : ChunkPage) (i : Fin 4096) : UInt8 :=
  (p.chunk (chunkIndex i)).getByte (chunkOffset i)

def setByte (p : ChunkPage) (i : Fin 4096) (b : UInt8) : ChunkPage :=
  p.setChunk (chunkIndex i) ((p.chunk (chunkIndex i)).setByte (chunkOffset i) b)

def toListLE (p : ChunkPage) : List UInt8 :=
  p.c0.toListLE ++ p.c1.toListLE ++ p.c2.toListLE ++ p.c3.toListLE

/-- The page whose chunks are the four 1024-byte slices of `bs`. -/
def ofListLE (bs : List UInt8) : ChunkPage :=
  ⟨Blake3Chunk.ofListLE (bs.take 1024), Blake3Chunk.ofListLE ((bs.drop 1024).take 1024),
    Blake3Chunk.ofListLE ((bs.drop 2048).take 1024), Blake3Chunk.ofListLE (bs.drop 3072)⟩

def zero : ChunkPage := ⟨Blake3Page.zero, Blake3Page.zero, Blake3Page.zero, Blake3Page.zero⟩

instance : StoragePage ChunkPage where
  zero := zero
  ofListLE := ofListLE
  toListLE := toListLE
  getByte := getByte
  setByte := setByte
  chunk := chunk

end ChunkPage

end Silmaril
