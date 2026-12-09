module

public import Silmaril.Crypto.Blake3.Tree.Defs
public import Silmaril.Crypto.Blake3.O256.Defs
public import Silmaril.Prelude.BinTree.Defs

/-! # BLAKE3 as a fold over left-balanced chunk trees

The byte string is cut into chunks (`chunkAt`, `chunkCount`; 1024 bytes for BLAKE3, and the empty
input is one empty chunk). The chunks are the leaves of a left-balanced tree:

* `chunkTree width first bytes : BinTree Chunk` (plain), `chunkATree` (annotated with
  `ChunkSpan` metadata on each node), and `chunkLBTree` (the same tree as an `LBTree`, indexed by
  the chunk count).
* `cvATree compress width first bytes : ATree ChunkSpan O256`: the chunk tree with every chunk
  replaced by its chaining value.
* `cvFold parent : BinTree O256 → O256`: the plain fold over CV leaves, parameterized by the
  parent compression only.

Every function takes the compression function `compress : Input → CV` as a parameter, so the
same views serve the specification `compress32` and any faster backend proved equal to it.

**Root stage.** BLAKE3 does not output the fold of the whole tree. The top node is compressed
again with the ROOT flag (and, for a single-chunk input, the last block of that chunk is
compressed with ROOT and counter 0), so `rootOutput` uses `BinTree.foldRoot`: subtrees are folded
to internal CVs, then the root is evaluated by a separate function. `hashFold` takes the first
32 bytes of that root output. The internal CV of the whole tree is never the hash.

The equivalence with the relational specification (`Trace`, `eval?`, `hash?`) is in
`Silmaril.Crypto.Blake3.Fold.Thms`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

/-- A chunk leaf: its chunk index (the BLAKE3 counter) and its bytes. -/
structure Chunk where
  index : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

/-- Node metadata: first chunk index, number of chunks and number of bytes below the node. -/
structure ChunkSpan where
  first : Nat
  chunks : Nat
  size : Nat
  deriving DecidableEq, Repr

def ChunkSpan.ofChunk (chunk : Chunk) : ChunkSpan := ⟨chunk.index, 1, chunk.bytes.length⟩

def ChunkSpan.join (left right : ChunkSpan) : ChunkSpan :=
  ⟨left.first, left.chunks + right.chunks, left.size + right.size⟩

/-- The number of `width`-byte chunks of `size` bytes. The empty input has one (empty) chunk. -/
def chunkCount (width size : Nat) : Nat := (size - 1) / width + 1

/-- Chunk `i` of `bytes`, numbered from `first`. -/
def chunkAt (width first : Nat) (bytes : Bytes) (i : Nat) : Chunk :=
  ⟨first + i, (bytes.drop (width * i)).take width⟩

/-- The left-balanced chunk tree of `bytes`, with `width`-byte chunks numbered from `first`. -/
def chunkTree (width first : Nat) (bytes : Bytes) : BinTree Chunk :=
  BinTree.balanced (chunkAt width first bytes) (chunkCount width bytes.length)

/-- The chunk tree with a `ChunkSpan` on every node. -/
def chunkATree (width first : Nat) (bytes : Bytes) : ATree ChunkSpan Chunk :=
  (chunkTree width first bytes).annotate ChunkSpan.ofChunk ChunkSpan.join

/-- The chunk tree as an `LBTree`, indexed by its chunk count. -/
def chunkLBTree (width first : Nat) (bytes : Bytes) : LBTree Chunk (chunkCount width bytes.length) :=
  LBTree.ofFn (chunkAt width first bytes) _ (Nat.succ_pos _) 0

/-! ## Compression-parameterized evaluation -/

section Compress

variable (compress : Input → CV)

/-- The blocks of one chunk, compressed in sequence (`more` counts the non-final blocks). With
`root`, the final block carries the ROOT flag and counter 0. -/
def chunkChain (root : Bool) (chunk : Nat) : Nat → Bool → CV → Bytes → CV
  | 0, first, cv, bytes => compress (chunkInput root first true chunk cv bytes)
  | more + 1, first, cv, bytes =>
    chunkChain root chunk more false (compress (chunkInput false first false chunk cv (bytes.take 64)))
      (bytes.drop 64)

/-- A chunk's chaining value (`root = false`) or its root output (`root = true`). -/
def chunkOutput (root : Bool) (chunk : Chunk) : CV :=
  chunkChain compress root chunk.index ((chunk.bytes.length - 1) / 64) true iv chunk.bytes

/-- A parent's chaining value (`root = false`) or root output (`root = true`). -/
def parentOutput (root : Bool) (left right : CV) : CV := compress (parentInput root left right)

/-- The (non-root) chaining value of a chunk. -/
def chunkCV (chunk : Chunk) : O256 := (chunkOutput compress false chunk).toO256

/-- The (non-root) parent compression on packed CVs. -/
def parentCV (left right : O256) : O256 := (parentOutput compress false left.toCV right.toCV).toO256

/-- The chunk tree with every chunk replaced by its chaining value. -/
def cvATree (width first : Nat) (bytes : Bytes) : ATree ChunkSpan O256 :=
  (chunkATree width first bytes).mapLeaves (chunkCV compress)

/-- The root output of a chunk tree: inner nodes are folded to chaining values, then the top
node (a single chunk, or a parent of two subtree CVs) is compressed with the ROOT flag. -/
def rootOutput (tree : BinTree Chunk) : CV :=
  tree.foldRoot (chunkOutput compress true) (fun left right => parentOutput compress true left.toCV right.toCV)
    (chunkCV compress) (parentCV compress)

/-- The 32-byte BLAKE3 hash, computed through the chunk tree. -/
def hashFold (bytes : Bytes) : Bytes := digestBytes (rootOutput compress (chunkTree 1024 0 bytes))

end Compress

/-- The fold over a plain tree of chaining values, parameterized by the parent compression. -/
def cvFold (parent : O256 → O256 → O256) (tree : BinTree O256) : O256 := tree.fold id parent

/-! ## Adapters for the existing `Shape` / `Opening` API -/

/-- The chunk tree of a shape: each leaf takes its chunk index from the shape and its bytes from
splitting `bytes` by the shape's sizes (as `disclose` does). -/
def Shape.chunks : Shape → Bytes → BinTree Chunk
  | .leaf chunk _, bytes => .leaf ⟨chunk, bytes⟩
  | .fork left right, bytes =>
    .node (left.chunks (bytes.take left.size)) (right.chunks (bytes.drop left.size))

/-- A shape as a plain tree of `(chunk index, size)` leaves. -/
def Shape.toBinTree : Shape → BinTree (Nat × Nat)
  | .leaf chunk size => .leaf (chunk, size)
  | .fork left right => .node left.toBinTree right.toBinTree

def Shape.ofBinTree : BinTree (Nat × Nat) → Shape
  | .leaf (chunk, size) => .leaf chunk size
  | .node left right => .fork (Shape.ofBinTree left) (Shape.ofBinTree right)

end Silmaril.Crypto.Blake3
