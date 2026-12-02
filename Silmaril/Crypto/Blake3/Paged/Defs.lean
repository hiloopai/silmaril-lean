module

public import Silmaril.Crypto.Blake3.Swar.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! # BLAKE3 over zero-padded 4 KiB pages (prototype emission boundary)

A file of logical length `len` is held as a list of **page literals**. Page `i` is the
little-endian `Nat` of bytes `[4096 i, 4096 i + 4096)`, the form of a `KBytes` leaf. The bytes past
`len` are zero (`padded`). These definitions are the boundary that `blake3_pages_def`
(`Silmaril.Crypto.Blake3.Paged.Elab`) emits against. They take `len` and a page list, and they
fix no public page type. The 4 KiB storage-page type and the logical-length/zero-padding API are
owned elsewhere; once they exist, `pages` becomes their `toNat` view.

**Two indices.** A page index `i` counts 4 KiB storage pages. A chunk index `j` is the BLAKE3
chunk counter: chunk `j` is bytes `[1024 j, 1024 j + 1024)` cut at `len`, which is sub-chunk
`j % 4` of page `j / 4`. Zero padding is storage only and is never hashed. Chunks lie
entirely below `len` except the last, which holds `chunkLen len j ≤ 1024` bytes. The empty file
has no page but one (empty) chunk.

* `bytes len pages` are the logical bytes (`KBytes.chunksBytes 4096`), and `tree len pages` the
  canonical left-balanced `KBytes` tree over the pages, whose leaves carry logical lengths.
* `leafCV len pages j` is the **non-root** chaining value of chunk `j`, computed on the page
  literal (`chunkOutputNat`, with no byte list).
* `rootOf len pages cv` is the root output from chunk chaining values `cv`. With more than one
  chunk, it is the ROOT-flagged parent of the two left-balanced subtree folds. With one chunk, it
  is the ROOT-flagged chunk output, and no chaining value is used.

`Silmaril.Crypto.Blake3.Paged.Thms` proves `hashFold compress32 (bytes len pages)` equal to
`digestBytes (rootOf len pages (leafCV len pages)).toCV`, and that `leafCV` is the specification
`chunkCV compress32` of `chunkAt`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Paged

open Silmaril.Crypto.Blake3.Swar

/-- The logical bytes of the pages (each page cut at the remaining length). -/
def bytes (len : Nat) (pages : List Nat) : Bytes := KBytes.chunksBytes 4096 len pages

/-- The canonical left-balanced tree over the pages. Leaves hold logical lengths, and the last
leaf's value is the zero-padded page. -/
def tree (len : Nat) (pages : List Nat) : KBytes := KBytes.ofChunks 4096 len pages

/-- Exactly `⌈len / 4096⌉` pages, each with zero bytes past the logical length. -/
def padded : Nat → List Nat → Bool
  | len, [] => len == 0
  | len, page :: pages =>
    Nat.blt 0 len && Nat.blt page (2 ^ (8 * Nat.min 4096 len)) && padded (len - 4096) pages

/-- The number of bytes of BLAKE3 chunk `j` below `len`. -/
def chunkLen (len j : Nat) : Nat := Nat.min 1024 (Nat.sub len (Nat.mul 1024 j))

/-- The page holding chunk `j`, shifted so that chunk `j` is its low 1024 digits. -/
def chunkVal (pages : List Nat) (j : Nat) : Nat :=
  Nat.shiftRight (pages.getD (j / 4) 0) (Nat.mul 8192 (j % 4))

/-- The non-root chaining value of chunk `j`. -/
def leafCV (len : Nat) (pages : List Nat) (j : Nat) : O256 :=
  BitVec.ofNat 256 (chunkOutputNat false j (chunkLen len j) (chunkVal pages j))

/-- The fold of the left-balanced tree with leaves `leaf offset, …, leaf (offset + n - 1)`
(`BinTree.balanced`), by structural recursion on `fuel` (enough when `n ≤ fuel + 1`). -/
def foldRange {β : Type} (leaf : Nat → β) (node : β → β → β) : Nat → Nat → Nat → β
  | 0, _, offset => leaf offset
  | fuel + 1, n, offset =>
    if 1 < n then
      node (foldRange leaf node fuel (BinTree.leftLeaves n) offset)
        (foldRange leaf node fuel (n - BinTree.leftLeaves n) (offset + BinTree.leftLeaves n))
    else leaf offset

/-- The root output of a paged file, from the non-root chaining values `cv j` of its chunks. -/
def rootOf (len : Nat) (pages : List Nat) (cv : Nat → O256) : O256 :=
  let n := chunkCount 1024 len
  if 1 < n then
    BitVec.ofNat 256 (parentNat true
      (foldRange cv parentCVSwar n (BinTree.leftLeaves n) 0).toNat
      (foldRange cv parentCVSwar n (n - BinTree.leftLeaves n) (BinTree.leftLeaves n)).toNat)
  else BitVec.ofNat 256 (chunkOutputNat true 0 (chunkLen len 0) (chunkVal pages 0))

/-- The left-balanced fold of a list of chaining values, splitting with `take`/`drop` (enough
fuel when `cvs.length ≤ fuel + 1`). This is the form the kernel evaluates. Each level walks the
list once, so `n` leaves cost `O(n log n)` list steps. Indexing with `getD` would cost
`O(n²)`. -/
def foldList (node : O256 → O256 → O256) : Nat → List O256 → O256
  | 0, cvs => cvs.headD 0
  | fuel + 1, cvs =>
    if 1 < cvs.length then
      node (foldList node fuel (cvs.take (BinTree.leftLeaves cvs.length)))
        (foldList node fuel (cvs.drop (BinTree.leftLeaves cvs.length)))
    else cvs.headD 0

/-- `rootOf` over a list of chunk chaining values (`Thms.rootOfList_eq`). -/
def rootOfList (len : Nat) (pages : List Nat) (cvs : List O256) : O256 :=
  let n := chunkCount 1024 len
  if 1 < n then
    BitVec.ofNat 256 (parentNat true
      (foldList parentCVSwar n (cvs.take (BinTree.leftLeaves n))).toNat
      (foldList parentCVSwar n (cvs.drop (BinTree.leftLeaves n))).toNat)
  else BitVec.ofNat 256 (chunkOutputNat true 0 (chunkLen len 0) (chunkVal pages 0))

end Silmaril.Crypto.Blake3.Paged
