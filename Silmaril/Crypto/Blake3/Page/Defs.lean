module

public import Silmaril.Crypto.Blake3.Fold.Defs
public import Silmaril.Prelude.Sector.Page.Defs

/-! # BLAKE3 over pages: chaining values from numeric sectors

A `Blake3Page` stores 1024 bytes as two `Sector`s, each a little-endian number below `2 ^ 4096`,
in stream order. This module computes BLAKE3 chunk chaining values and root outputs from those
numbers. It does not build the byte list.

## Blocks from numbers

Byte `i` of a little-endian number `m` is base-256 digit `i`. So word `j` of the 64-byte block at
byte offset `64 k` is `m >>> (512 k + 32 j)` truncated to 32 bits. `blockOfNat m` reads the 16
words of the low 512 bits of `m`. `numChain` runs the blocks of one chunk and shifts `m` right by
512 bits after each block. It has the same recursion, counters, flags and block lengths as the
specification's `chunkChain`. The final block masks `m` to the chunk's remaining bytes. This mask
is the block padding of the BLAKE3 specification (`paddedBlock`), and `blockLen` records the true
length. No zero byte becomes a message byte.

`pageOutput` runs a full page from its sectors in stream order: blocks `0 … 7` come from
`first.val`, blocks `8 … 15` from `second.val`. The page's 8192-bit number is not built.

## What is optimized, and what is not

The difference is in preparing compression inputs. The specification path is
`Blake3Page.toListLE` (1024 `UInt8`s), then `List.take`/`List.drop` per block, then `paddedBlock`
(a 64-entry `Vector.ofFn` and `loadWords`). The numeric path does one shift per block and one shift
per word. The compression function is a parameter (`compress : Input → CV`) and is unchanged: every
definition here takes it as an argument. Any backend proved equal to `compress32` plugs in by
substitution (`Silmaril.Crypto.Blake3.Page.Thms`).

## Inputs made of pages

* `PageChunk`: a chunk index, a page and a **logical length** `len`. The chunk's bytes are the first
  `len` bytes of the page (all 1024 bytes once `len ≥ 1024`). Bytes past `len` are never hashed.
* `PagedInput`: the first chunk index, the pages in stream order, and the logical message size.
  `PagedInput.Valid` asks for exactly `⌈size / 1024⌉` pages. The empty input has no pages and is
  one empty chunk, as in BLAKE3.
* `PagedInput.ofPagesTail first pages tail`: full pages followed by an **explicit short tail** of
  bytes. The tail is stored in its own page with its length recorded. It is not padded into the
  message.

The chunk tree is `BinTree.balanced` over `PagedInput.chunkAt`, the same left-balanced shape as
`chunkTree`. It is also an `LBTree` (`PagedInput.lbTree`) and an `ATree` with `ChunkSpan` metadata
(`PagedInput.aTree`). `pageTreeCV` and `pageTreeRoot` fold any tree of page chunks. As in
`Silmaril.Crypto.Blake3.Fold`, the root stage is separate. A single-chunk input is the chunk's
ROOT output, with counter 0 on its last block. A larger input is a ROOT parent compression.

## The 1024-byte boundary

This module uses `Blake3Page` from `Silmaril.Prelude.Sector.Page` and defines no other 1024-byte
type. A future canonical 1024-byte chunk type would need only an adapter to `Blake3Page` (its
`toListLE`) to reuse these theorems.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

open Silmaril

/-! ## Blocks and inputs from numbers -/

/-- The little-endian 32-bit word at bits `[32 j, 32 j + 32)` of `m`. -/
def wordAt (m j : Nat) : UInt32 := UInt32.ofNat (m >>> (32 * j))

/-- The 16 little-endian words of bits `[0, 512)` of `b`. It is written as a literal vector
rather than with `Vector.ofFn`, so the kernel reduces it without an array loop. -/
def blockWords (b : Nat) : Block :=
  #v[wordAt b 0, wordAt b 1, wordAt b 2, wordAt b 3, wordAt b 4, wordAt b 5, wordAt b 6,
    wordAt b 7, wordAt b 8, wordAt b 9, wordAt b 10, wordAt b 11, wordAt b 12, wordAt b 13,
    wordAt b 14, wordAt b 15]

/-- The block of the low 512 bits of `m`. `m` is cut to 512 bits first, so each word shift
works on a number of at most 512 bits rather than on the whole sector. -/
def blockOfNat (m : Nat) : Block := blockWords (m % 2 ^ 512)

/-- The compression input for a chunk block that is already loaded as words, with block length
`len`. `chunkInput` is this function applied to `paddedBlock bytes` and `bytes.length`. -/
def wordsInput (root first last : Bool) (chunk : Nat) (cv : CV) (block : Block) (len : Nat) : Input :=
  ⟨cv, block, if root then 0 else UInt64.ofNat chunk, UInt32.ofNat len,
    (if first then 1 else 0) + (if last then 2 else 0) + (if root then 8 else 0)⟩

section Compress

variable (compress : Input → CV)

/-- The blocks of one chunk read from a number, as `chunkChain` reads them from bytes. `more`
counts the non-final 64-byte blocks, `len` is the number of bytes left, and block `0` is the low
512 bits of `m`. The final block is masked to its `len` bytes, which is `paddedBlock`'s zero
padding. -/
def numChain (root : Bool) (chunk : Nat) : Nat → Bool → CV → Nat → Nat → CV
  | 0, first, cv, len, m => compress (wordsInput root first true chunk cv (blockOfNat (m % 256 ^ len)) len)
  | more + 1, first, cv, len, m =>
    numChain root chunk more false (compress (wordsInput false first false chunk cv (blockOfNat m) 64))
      (len - 64) (m >>> 512)

/-- `k` non-final 64-byte blocks of `m`, compressed in sequence. -/
def numSteps (chunk : Nat) : Nat → Bool → CV → Nat → CV
  | 0, _, cv, _ => cv
  | k + 1, first, cv, m =>
    numSteps chunk k false (compress (wordsInput false first false chunk cv (blockOfNat m) 64)) (m >>> 512)

/-- The output of the chunk of `len ≤ 1024` bytes whose little-endian value is `m`. Only the low
`len` bytes of `m` are read. -/
def numChunkOutput (root : Bool) (chunk len m : Nat) : CV :=
  numChain compress root chunk ((len - 1) / 64) true iv len m

/-- A full page's chaining value (`root = false`) or root output (`root = true`), as chunk
`chunk`. Blocks `0 … 7` come from the first sector and blocks `8 … 15` from the second. -/
def pageOutput (root : Bool) (chunk : Nat) (page : Blake3Page) : CV :=
  numChain compress root chunk 7 false (numSteps compress chunk 8 true iv page.first.val) 512
    page.second.val

/-- A full page's (non-root) chaining value as an `O256`. -/
def pageCV (chunk : Nat) (page : Blake3Page) : O256 := (pageOutput compress false chunk page).toO256

end Compress

/-! ## Page chunks -/

/-- A chunk stored in a page: chunk index `index`, and the first `len` bytes of `page` (all 1024
once `len ≥ 1024`). The bytes past `len` are never hashed. -/
structure PageChunk where
  index : Nat
  page : Blake3Page
  len : Nat
  deriving DecidableEq

namespace PageChunk

/-- The chunk's message bytes: the first `len` bytes of the page. -/
def bytes (c : PageChunk) : Bytes := c.page.toListLE.take c.len

/-- The byte-level chunk of the specification. -/
def toChunk (c : PageChunk) : Chunk := ⟨c.index, c.bytes⟩

/-- The chunk's output. A full page uses the sector path `pageOutput`. A partial page uses
`numChunkOutput` on the page's number, which reads only the first `len` bytes. -/
def output (compress : Input → CV) (root : Bool) (c : PageChunk) : CV :=
  if 1024 ≤ c.len then pageOutput compress root c.index c.page
  else numChunkOutput compress root c.index c.len c.page.toNat

/-- The chunk's (non-root) chaining value. -/
def cv (compress : Input → CV) (c : PageChunk) : O256 := (c.output compress false).toO256

end PageChunk

/-! ## Trees of page chunks -/

section Compress

variable (compress : Input → CV)

/-- The (non-root) chaining value of a tree of page chunks. -/
def pageTreeCV (tree : BinTree PageChunk) : O256 := tree.fold (PageChunk.cv compress) (parentCV compress)

/-- The root output of a tree of page chunks. Inner nodes fold to chaining values, then the top
node gets the ROOT flag, as in `rootOutput`. -/
def pageTreeRoot (tree : BinTree PageChunk) : CV :=
  tree.foldRoot (PageChunk.output compress true)
    (fun left right => parentOutput compress true left.toCV right.toCV)
    (PageChunk.cv compress) (parentCV compress)

end Compress

/-! ## Inputs as lists of pages -/

/-- A BLAKE3 input (or a subtree of one) stored as pages. `pages` are in stream order. The message
is the first `size` bytes of their concatenation, and its chunks are numbered from `first`. -/
structure PagedInput where
  first : Nat := 0
  pages : List Blake3Page
  size : Nat
  deriving DecidableEq

namespace PagedInput

/-- Exactly `⌈size / 1024⌉` pages: no missing page and no unused one. Only the last page can be
partial, and the empty input has no pages. -/
def Valid (x : PagedInput) : Prop := x.pages.length = (x.size + 1023) / 1024

instance (x : PagedInput) : Decidable x.Valid := inferInstanceAs (Decidable (_ = _))

/-- The message bytes: the first `size` bytes of the pages. -/
def bytes (x : PagedInput) : Bytes := (x.pages.flatMap Blake3Page.toListLE).take x.size

/-- The number of chunks, as in the specification (the empty input has one empty chunk). -/
def chunkCount (x : PagedInput) : Nat := Blake3.chunkCount 1024 x.size

/-- Chunk `i`: page `i`, with the bytes of the message that fall in it. -/
def chunkAt (x : PagedInput) (i : Nat) : PageChunk :=
  ⟨x.first + i, x.pages.getD i Blake3Page.zero, min 1024 (x.size - 1024 * i)⟩

/-- The left-balanced tree of the page chunks. -/
def tree (x : PagedInput) : BinTree PageChunk := BinTree.balanced x.chunkAt x.chunkCount

/-- The same tree as an `LBTree`, indexed by the chunk count. -/
def lbTree (x : PagedInput) : LBTree PageChunk x.chunkCount :=
  LBTree.ofFn x.chunkAt _ (Nat.succ_pos _) 0

/-- The same tree with `ChunkSpan` metadata (first chunk, chunk count, byte count) on each node. -/
def aTree (x : PagedInput) : ATree ChunkSpan PageChunk :=
  x.tree.annotate (fun c => ChunkSpan.ofChunk c.toChunk) ChunkSpan.join

/-- The (non-root) chaining value of the input as a subtree starting at chunk `first`. -/
def cv (compress : Input → CV) (x : PagedInput) : O256 := pageTreeCV compress x.tree

/-- The root output (meaningful for `first = 0`). -/
def rootOutput (compress : Input → CV) (x : PagedInput) : CV := pageTreeRoot compress x.tree

/-- The 32-byte BLAKE3 digest computed from the pages. -/
def hash (compress : Input → CV) (x : PagedInput) : Bytes := digestBytes (x.rootOutput compress)

/-- The 32-byte digest as an `O256`. -/
def hash256 (compress : Input → CV) (x : PagedInput) : O256 := (x.rootOutput compress).toO256

/-- Whole pages: the message is all `1024 * pages.length` bytes. -/
def ofPages (first : Nat) (pages : List Blake3Page) : PagedInput := ⟨first, pages, 1024 * pages.length⟩

/-- The page holding a tail of at most 1024 bytes in its low bytes. The other bytes are zero, and
`ofPagesTail` records the tail's length, so they are not message bytes. -/
def tailPage (tail : Bytes) : Blake3Page := Blake3Page.ofNatWrap (KBytes.leVal tail)

/-- Full pages followed by an explicit short tail (`tail.length < 1024` in intended use). An empty
tail adds no page. -/
def ofPagesTail (first : Nat) (pages : List Blake3Page) (tail : Bytes) : PagedInput :=
  ⟨first, if tail = [] then pages else pages ++ [tailPage tail], 1024 * pages.length + tail.length⟩

end PagedInput

end Silmaril.Crypto.Blake3
