module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
public import Silmaril.Crypto.Blake3.Chunk1024.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.PackedNat.Sector.Thms
public import Silmaril.Prelude.BinTree.Thms

/-! # BLAKE3 over paged bytes with one number per chunk

`PagedBytes Packed8192` stores a byte string as its logical size and a left-balanced tree
(`PageTree`) of 1024-byte chunks, each **one** bounded 8192-bit number (`Packed8192`,
little-endian). This module gives it the generic byte and chunk views, so every theorem of
`Silmaril.Crypto.Blake3.Page.Paged` applies, and a direct hash, `PagedBytes.blake3HashPacked`.

**The direct hash.** `treeCV` and `treeRoot` recurse over the `LBTree` of chunks, carrying the
index of the first chunk of each subtree. They build no list: chunk `i` is the leaf in hand,
its counter is the offset, and its logical length is `min 1024 (size - 1024 i)`. A full chunk is
compressed by `Chunk1024.compress1024` (sixteen constant shifts of the one number). A partial last
chunk goes through `Swar.chunkOutputNat`, which reads only its `len` bytes. Parents are
`Swar.parentNat`, and the top node carries ROOT (a single chunk is its own ROOT output with
counter `0`; the empty string has no pages and is the one empty chunk).

**The existing path.** `PagedBytes.blake3HashSwar` (generic in the page type) goes through
`blake3Chunks`/`blake3Input`: a list of the chunks, each turned into two sectors
(`Blake3Page.ofPacked`), indexed by position in a `BinTree.balanced` tree. Theorem
`blake3HashPacked_eq` proves the direct hash equal to it for every input, hence to
`hashFold compress32 x.toBytes`.

**Scoped adapter.** The byte and chunk views of `Packed8192` are `scoped` instances of
`Silmaril.Crypto.Blake3.PackedPage`: `open Silmaril.Crypto.Blake3.PackedPage` to use
`PagedBytes Packed8192`. The 8192-bit type is `main`'s canonical `Packed8192`; this module adds
no 8192-bit type of its own and will follow the canonical concrete name.

**Short tails.** A leaf of logical length `len < 1024` hashes exactly its `len` bytes: the zero
padding above them is never hashed, and its value does not matter (`PackedPage.leafOutput_spec`,
`leafOutput_mod`, `leafOutput_padTo`).

**Bridge to two sectors per chunk.** It reuses the canonical split and concatenation
(`Packed8192.toSectors`: low sector `val &&& mask 4096`, high sector `val >>> 4096`;
`Packed8192.ofSectors`/`Blake3Page.toPacked`). `toPackedChunks` and `toSectorChunks` convert
page by page in both directions and are mutually inverse; both keep the bytes, and so the digest
(`blake3HashPacked_toPackedChunks`, `blake3HashSwar_toSectorChunks`).
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

namespace Crypto.Blake3.PackedPage

/-- `Packed8192` as 1024 bytes in stream order (little-endian). **Scoped adapter:** active only
after `open Silmaril.Crypto.Blake3.PackedPage` (or `open scoped …`), so that it never competes with
a canonical byte view of the fixed-width type. -/
scoped instance packedByteView : ByteView Packed8192 1024 where
  bytes := PackedNat.toListLE
  ofBytes := PackedNat.ofListLEWrap
  width_pos := by decide
  length_bytes x := by simp
  bytes_ofBytes bs h := PackedNat.toListLE_of_ofListLE?_of_length
    (PackedNat.ofListLE?_eq_some_ofListLEWrap (by simp [h])) (by simp [h])
  ofBytes_bytes x := by
    have := PackedNat.ofListLE?_eq_some_ofListLEWrap (bits := 8192) (bs := x.toListLE) (by simp)
    rw [PackedNat.ofListLE?_toListLE (by decide)] at this
    exact (Option.some.inj this).symm

/-- A `Packed8192` is one BLAKE3 chunk (as two sectors, for the generic view). Scoped, as
`packedByteView`. -/
scoped instance packedChunkView : ChunkView Packed8192 1024 where
  count := 1
  chunk p _ := Blake3Page.ofPacked p
  width_eq := rfl
  bytes_eq p := by
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    show p.toListLE = _
    rw [Blake3Page.toListLE_eq_unpack, Blake3Page.ofPacked_eq, Blake3Page.toNat_ofNatWrap,
      Nat.mod_eq_of_lt p.isLt]
    rfl

/-- Chunk `index` with logical length `len`, held in `v`: `compress1024` for a full chunk,
`chunkOutputNat` for a partial one. A partial chunk is hashed as exactly its `len` logical
bytes: the zero padding above them is never hashed, and its value does not matter
(`leafOutput_spec`, `leafOutput_mod`). -/
def leafOutput (root : Bool) (index len v : Nat) : Nat :=
  if 1024 ≤ len then Chunk1024.compress1024 root index v else Swar.chunkOutputNat root index len v

/-- The chaining value of a subtree whose first chunk is chunk `first`, in a message of `size`
bytes. -/
def treeCV (size : Nat) : {n : Nat} → LBTree Packed8192 n → Nat → Nat
  | _, .leaf c, first => leafOutput false first (min 1024 (size - 1024 * first)) c.val
  | n, .node _ l r, first =>
    Swar.parentNat false (treeCV size l first) (treeCV size r (first + BinTree.leftLeaves n))

/-- The root output of the whole tree: the top node carries ROOT. -/
def treeRoot (size : Nat) : {n : Nat} → LBTree Packed8192 n → Nat
  | _, .leaf c => leafOutput true 0 (min 1024 (size - 1024 * 0)) c.val
  | n, .node _ l r => Swar.parentNat true (treeCV size l 0) (treeCV size r (BinTree.leftLeaves n))

/-- The root output of a page tree; the empty tree is the one empty chunk. -/
def pagesRoot (size : Nat) : {n : Nat} → PageTree Packed8192 n → Nat
  | _, .empty => Swar.chunkOutputNat true 0 0 0
  | _, .tree t => treeRoot size t

/-- Concatenating a chunk's two sectors keeps its bytes. -/
theorem toListLE_toPacked (p : Blake3Page) : p.toPacked.toListLE = p.toListLE := by
  rw [Blake3Page.toListLE_eq_unpack,
    show PackedNat.toListLE p.toPacked = KBytes.unpack (8192 / 8) p.toPacked.val from rfl,
    Blake3Page.val_toPacked]

/-- Splitting a chunk into two sectors keeps its bytes. -/
theorem toListLE_ofPacked (x : Packed8192) : (Blake3Page.ofPacked x).toListLE = x.toListLE := by
  rw [← toListLE_toPacked, Blake3Page.toPacked_ofPacked]

end Crypto.Blake3.PackedPage

theorem LBTree.toBinTree_map' {α β : Type} (f : α → β) : ∀ {n : Nat} (t : LBTree α n),
    (t.map f).toBinTree = t.toBinTree.map f
  | _, .leaf _ => rfl
  | _, .node _ l r => by
    simp only [LBTree.map, LBTree.toBinTree, BinTree.map, toBinTree_map' f l, toBinTree_map' f r]

theorem PageTree.toList_map' {α β : Type} (f : α → β) : ∀ {n : Nat} (t : PageTree α n),
    (t.map f).toList = t.toList.map f
  | _, .empty => rfl
  | _, .tree t => by
    simp only [PageTree.map, PageTree.toList, LBTree.leaves, LBTree.toBinTree_map', BinTree.leaves_map]

namespace PagedBytes

open Crypto.Blake3 Crypto.Blake3.PackedPage

/-- The BLAKE3 digest of the message, directly from the tree of one-number chunks: the 32
little-endian bytes of the root output (`KBytes.unpack 32`, which the kernel reduces about eight
times faster than `digestBytes` through `Vector.ofFn`; `digestBytes_eq_unpack` proves them equal). -/
def blake3HashPacked (x : PagedBytes Packed8192) : Crypto.Blake3.Bytes :=
  KBytes.unpack 32 (PackedPage.pagesRoot x.size x.pages)

/-- A two-sector-per-chunk paged string as one number per chunk (same size, same bytes):
each chunk is concatenated, `Blake3Page.toPacked p = Packed8192.ofSectors p.first p.second`. -/
def toPackedChunks (x : PagedBytes Blake3Page) : PagedBytes Packed8192 where
  size := x.size
  pages := x.pages.map Blake3Page.toPacked
  zero_suffix := by
    rw [PageTree.toList_map', List.flatMap_map]
    exact (congrArg (fun f => (x.pages.toList.flatMap f).drop x.size)
      (funext Crypto.Blake3.PackedPage.toListLE_toPacked)).trans x.zero_suffix

/-- A one-number-per-chunk paged string as two sectors per chunk (same size, same bytes): each
chunk is split by `Packed8192.toSectors` (low sector `val &&& mask 4096`, high sector
`val >>> 4096`), which is `Blake3Page.ofPacked`. -/
def toSectorChunks (x : PagedBytes Packed8192) : PagedBytes Blake3Page where
  size := x.size
  pages := x.pages.map Blake3Page.ofPacked
  zero_suffix := by
    rw [PageTree.toList_map', List.flatMap_map]
    exact (congrArg (fun f => (x.pages.toList.flatMap f).drop x.size)
      (funext Crypto.Blake3.PackedPage.toListLE_ofPacked)).trans x.zero_suffix

end PagedBytes

end Silmaril
