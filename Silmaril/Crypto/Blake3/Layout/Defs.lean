module

public import Silmaril.Crypto.Blake3.Page.Packed.Defs
public import Silmaril.Crypto.Blake3.Wide.Defs
public import Silmaril.Prelude.PackedNat.Log.Defs

/-! # BLAKE3 over physical page layouts: 4 KiB, 1 KiB and 512-byte leaves

Three sizes are kept apart here:

* **Physical page** (the leaf of the storage tree): `2 ^ h` bytes held in one bounded
  little-endian number `PackedLog h`, the same family as the sectors of
  `Silmaril.Machine.HDD`. This module covers `h = 12` (4096 bytes), `h = 10` (1024 bytes) and
  `h = 9` (512 bytes).
* **BLAKE3 chunk**: always 1024 bytes, numbered by its byte offset `/ 1024`. Chunk numbering,
  counters, the ROOT flag and the end of the message are the specification's and do not depend
  on the page size.
* **Module grouping** (how a generator splits pages into Lean modules) is not visible here. It
  only decides where chaining values are certified (`Silmaril.Crypto.Blake3.Layout.Thms`).

A file is `PagedBytes (PackedLog h)`: its logical size and a **left-balanced** tree (`PageTree`)
of `⌈size / 2 ^ h⌉` pages. Bytes past the size are zero and are never hashed.

## Pages of `2 ^ g` chunks (`h = g + 10`)

A page of `2 ^ g` chunks covers an aligned subtree of the BLAKE3 chunk tree, cut at the end of
the message. `spanOutput root size g first v` computes it from the page's number `v`: chunk
`first + j` is `v >>> 8192 j`. If the message ends in the left half, the right half does not
exist and the left half is the whole subtree; otherwise the two halves meet in a parent. A full
chunk uses `Chunk1024.compress1024` and the partial last chunk `Swar.chunkOutputNat`
(`PackedPage.leafOutput`), which reads only its logical bytes.

`treeOutput root g size t first` folds a page tree whose first page is page `first`. A node
with `n` pages puts `leftLeaves n` on the left, as `LBTree` does, which is exactly the split of
the chunk tree: `leftLeaves (2 ^ g (n - 1) + k) = 2 ^ g leftLeaves n` for `1 ≤ k ≤ 2 ^ g`.

## 512-byte pages: two pages per chunk

With `h = 9` a chunk is two adjacent pages. In a left-balanced tree of `n` sectors every node
of two leaves is an aligned pair, so it is one chunk (`PackedLog.join`), and a single trailing
sector is a chunk of at most 512 bytes. `halfOutput` folds the tree with that rule; larger
nodes are parents, again because `leftLeaves ⌈n / 2⌉ = leftLeaves n / 2` for `n ≥ 3`.

## Root and digest

`root = true` marks the top: a parent with flags `PARENT | ROOT`, or for a one-chunk message the
chunk's ROOT output with counter `0`. The empty message has no pages and is the one empty chunk.
The digest is the 32 low bytes of the root output (`KBytes.unpack 32`).

The theorems (`Silmaril.Crypto.Blake3.Layout.Thms`) prove each digest equal to
`hashFold compress32 x.toBytes` for every input, and give the composition and wide-batch lemmas
that staged certificates use.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Crypto.Blake3.Layout

open PackedPage (leafOutput)

/-! ## Byte views -/

/-- `PackedLog h` as `2 ^ h` bytes in stream order (little-endian). Scoped: active after
`open Silmaril.Crypto.Blake3.Layout`. -/
scoped instance logByteView (h : Nat) : ByteView (PackedLog h) (2 ^ h) where
  bytes := PackedNat.toListLE
  ofBytes := PackedNat.ofListLEWrap
  width_pos := Nat.two_pow_pos h
  length_bytes x := by simp
  bytes_ofBytes bs hl := PackedNat.toListLE_of_ofListLE?_of_length
    (PackedNat.ofListLE?_eq_some_ofListLEWrap (by simp [hl])) (by simp [hl])
  ofBytes_bytes x := by
    have := PackedNat.ofListLE?_eq_some_ofListLEWrap (bits := 8 * 2 ^ h) (bs := x.toListLE)
      (by simp)
    rw [PackedNat.ofListLE?_toListLE (by simp)] at this
    exact (Option.some.inj this).symm

/-! ## Pages of `2 ^ g` chunks -/

/-- The output of the chunks `first, …, first + 2 ^ g - 1` of a `size`-byte message, cut at the
end of the message, where chunk `first + j` is `v >>> 8192 j`. `root` marks the top node. -/
def spanOutput (root : Bool) (size : Nat) : (g first v : Nat) → Nat
  | 0, first, v => leafOutput root first (min 1024 (size - 1024 * first)) v
  | g + 1, first, v =>
    if size ≤ 1024 * (first + 2 ^ g) then spanOutput root size g first v
    else Swar.parentNat root (spanOutput false size g first v)
      (spanOutput false size g (first + 2 ^ g) (v >>> (8192 * 2 ^ g)))

/-- The output of a tree of pages of `2 ^ g` chunks whose first page is page `first`. -/
def treeOutput (root : Bool) (g size : Nat) : {n : Nat} → LBTree (PackedLog (g + 10)) n → Nat → Nat
  | _, .leaf p, first => spanOutput root size g (2 ^ g * first) p.val
  | n, .node _ l r, first =>
    Swar.parentNat root (treeOutput false g size l first)
      (treeOutput false g size r (first + BinTree.leftLeaves n))

/-- The root output of a whole page tree; the empty tree is the one empty chunk. -/
def pagesOutput (g size : Nat) : {n : Nat} → PageTree (PackedLog (g + 10)) n → Nat
  | _, .empty => Swar.chunkOutputNat true 0 0 0
  | _, .tree t => treeOutput true g size t 0

/-- The BLAKE3 digest of a file of pages of `2 ^ g` chunks. -/
def hash (g : Nat) (x : PagedBytes (PackedLog (g + 10))) : Bytes :=
  KBytes.unpack 32 (pagesOutput g x.size x.pages)

/-- The chunk numbers of the pages of a tree, in stream order (`2 ^ g` per page). The wide batch
reads them. -/
def chunkVals (g : Nat) {n : Nat} (t : LBTree (PackedLog (g + 10)) n) : List Nat :=
  t.leaves.flatMap fun p => (List.range (2 ^ g)).map fun j => p.val >>> (8192 * j)

/-! ## 512-byte pages -/

/-- The rightmost page of a tree. -/
def last {α : Type} : {n : Nat} → LBTree α n → α
  | _, .leaf a => a
  | _, .node _ _ r => last r

/-- The last page of a page tree holds no byte past the message: its number is below
`256 ^ k`, where `k` is the number of message bytes in it. The empty tree passes. -/
def lastPadded {h n : Nat} (size : Nat) : PageTree (PackedLog h) n → Bool
  | .empty => true
  | .tree t => Nat.blt (last t).val (256 ^ (size - 2 ^ h * (n - 1)))

/-- The leftmost page of a tree. -/
def head {α : Type} : {n : Nat} → LBTree α n → α
  | _, .leaf a => a
  | _, .node _ l _ => head l

/-- The output of a tree of 512-byte pages whose first page is sector `first` (even). A node of
two pages is one chunk; a single page is a chunk of at most 512 bytes. -/
def halfOutput (root : Bool) (size : Nat) : {n : Nat} → LBTree (PackedLog 9) n → Nat → Nat
  | _, .leaf s, first => leafOutput root (first / 2) (min 1024 (size - 512 * first)) s.val
  | n, .node _ l r, first =>
    if n = 2 then
      leafOutput root (first / 2) (min 1024 (size - 512 * first)) (PackedLog.join (head l) (head r)).val
    else
      Swar.parentNat root (halfOutput false size l first)
        (halfOutput false size r (first + BinTree.leftLeaves n))

/-- The root output of a whole tree of 512-byte pages. -/
def halfPagesOutput (size : Nat) : {n : Nat} → PageTree (PackedLog 9) n → Nat
  | _, .empty => Swar.chunkOutputNat true 0 0 0
  | _, .tree t => halfOutput true size t 0

/-- The BLAKE3 digest of a file of 512-byte pages. -/
def halfHash (x : PagedBytes (PackedLog 9)) : Bytes :=
  KBytes.unpack 32 (halfPagesOutput x.size x.pages)

/-- Adjacent pairs of numbers, low first (`a + 2 ^ 4096 b`); a trailing single stays. -/
def pairVals : List Nat → List Nat
  | a :: b :: rest => (a + 2 ^ 4096 * b) :: pairVals rest
  | l => l

/-- The chunk numbers of a tree of 512-byte pages. -/
def halfChunkVals {n : Nat} (t : LBTree (PackedLog 9) n) : List Nat :=
  pairVals (t.leaves.map PackedNat.val)

end Silmaril.Crypto.Blake3.Layout
