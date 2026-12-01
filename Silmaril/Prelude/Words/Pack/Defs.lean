module

import Silmaril.Prelude.Words.Defs

/-! # Packed word sequences: fixed-width words stored in bounded-Nat chunks

`KPackedWords (bitWidth chunkSize : Nat)` stores a sequence of unsigned words of
`bitWidth` bits, packing `chunkSize` words per chunk.  Each chunk is a single
`Fin (2 ^ (bitWidth * chunkSize))`, so for small chunk sizes this is one GMP word.

## Nat bit-cost note
The kernel uses GMP for arbitrary-precision integers.  Chunk costs by `bw * cs`:
- `≤ 63`: one GMP limb (fast, `decide +kernel` on small sequences).
- `= 128` (e.g., two UInt64): two GMP limbs (tractable for small sequences).
- `≥ 256`: several limbs; kernel reduction is slower but still correct.
For large sequences or chunk sizes, prefer the reference `KTokens W` view.

## No dependency on PR #6697
This module does **not** use `KTokens.take`, `KTokens.drop`, `KTokens.splitAt` or
`KTokens.splice` from the in-flight window/splice PR.  It is self-contained.

## Canonical tail/padding
When `size % chunkSize ≠ 0`, the last chunk holds `size % chunkSize` words in its
low-order bits and zero-padding in the high-order bits.  The field `lastFill`
records how many real words the last chunk holds; this equals `chunkSize` when the
last chunk is fully packed.

## Path-copy update (future work)
The current `set` operation rebuilds the chunk list (`O(numChunks)` per call).
A Words-local counted balanced binary tree with `setAt` can reduce this to `O(log
numChunks)` and will be introduced in a follow-up PR under `Words.Pack.BTree`.
The API shape (`KPackedWords`, `get`, `set`, `toRefKWord64`) is stable.
-/

namespace Silmaril.Words.Pack

/-! ## Chunk-level bit operations

Word `i` within a chunk is stored in bits `[i*bw, (i+1)*bw)` (little-endian within
the chunk: word 0 is in the **lowest** `bw` bits).
-/

/-- Extract word `i` from a packed chunk as a bounded Nat.
Returns `⟨0, _⟩` for out-of-range `i`. -/
def chunkGet (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) (i : Nat) : Fin (2 ^ bw) :=
  ⟨(chunk.val >>> (i * bw)) % 2 ^ bw,
   Nat.mod_lt _ (Nat.pos_pow_of_pos _ (by norm_num))⟩

/-- Extract all `cs` words from a chunk as a list. -/
def chunkToWordList (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) : List (Fin (2 ^ bw)) :=
  List.range cs |>.map (chunkGet bw cs chunk)

/-- Build a chunk from a list of at most `cs` words (zero-padded for fewer). -/
def chunkOfWordList (bw cs : Nat) (words : List (Fin (2 ^ bw))) : Fin (2 ^ (bw * cs)) :=
  let ws : List Nat := (words.take cs).map (·.val)
  let packed := ws.enum.foldl (fun acc ⟨j, w⟩ => acc + w * 2 ^ (j * bw)) 0
  ⟨packed % 2 ^ (bw * cs), Nat.mod_lt _ (Nat.pos_pow_of_pos _ (by norm_num))⟩

/-- Set word `i` in a chunk.  Reference implementation; O(cs) per call. -/
def chunkSet (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) (i : Nat) (v : Fin (2 ^ bw))
    : Fin (2 ^ (bw * cs)) :=
  let words := chunkToWordList bw cs chunk
  chunkOfWordList bw cs (words.set i v)

/-! ## KPackedWords: the full packed sequence

A sequence of `size` unsigned words of `bitWidth` bits, packed `chunkSize` words
per `Fin (2 ^ (bitWidth * chunkSize))` chunk.  Chunks are stored in a `List`
(a path-copy tree will replace this in a follow-up PR).

### Structural invariants
- `sizePos`: `size > 0`.
- `numChunks_eq`: number of chunks = ⌈size / chunkSize⌉.
- `lastFill_eq`: words in the last chunk = `size % chunkSize` (or `chunkSize` if
  exactly divisible).  The last chunk zero-pads in the high-order bits.
-/

/-- A non-empty packed word sequence of `bitWidth`-bit words, `chunkSize` per chunk. -/
structure KPackedWords (bitWidth chunkSize : Nat) where
  /-- Total number of words (≥ 1). -/
  size : Nat
  /-- The chunk list.  One entry per ⌈size / chunkSize⌉ chunks. -/
  chunks : List (Fin (2 ^ (bitWidth * chunkSize)))
  /-- How many real words the last chunk holds (1..chunkSize). -/
  lastFill : Nat
  /-- Size is positive. -/
  sizePos : 0 < size
  /-- lastFill is in [1, chunkSize]. -/
  lastFillPos : 0 < lastFill
  /-- lastFill ≤ chunkSize. -/
  lastFillBound : lastFill ≤ chunkSize
  /-- Number of chunks equals ceiling division. -/
  numChunks_eq : chunks.length =
    if chunkSize = 0 then 0 else (size + chunkSize - 1) / chunkSize
  /-- lastFill covers the remainder (or chunkSize if exactly divisible). -/
  lastFill_eq : lastFill =
    if chunkSize = 0 ∨ size % chunkSize = 0 then chunkSize else size % chunkSize
  deriving Repr

namespace KPackedWords

variable {bw cs : Nat}

/-- Get word `i`. Returns `⟨0, _⟩` for out-of-bounds indices or `cs = 0`. -/
def get (pw : KPackedWords bw cs) (i : Nat) : Fin (2 ^ bw) :=
  if hcs : cs = 0 then ⟨0, Nat.pos_pow_of_pos _ (by norm_num)⟩
  else if i < pw.size then
    let chunkIdx := i / cs
    let wordIdx  := i % cs
    match pw.chunks[chunkIdx]? with
    | some chunk => chunkGet bw cs chunk wordIdx
    | none       => ⟨0, Nat.pos_pow_of_pos _ (by norm_num)⟩
  else ⟨0, Nat.pos_pow_of_pos _ (by norm_num)⟩

/-- Set word `i` using a list rebuild.  Returns the unchanged value if `i ≥ size`.
(A path-copy tree will make this O(log numChunks) in a follow-up PR.) -/
def set (pw : KPackedWords bw cs) (i : Nat) (v : Fin (2 ^ bw)) : KPackedWords bw cs :=
  if cs = 0 then pw
  else if i < pw.size then
    let chunkIdx := i / cs
    let wordIdx  := i % cs
    match pw.chunks[chunkIdx]? with
    | none   => pw
    | some c =>
      { pw with chunks := pw.chunks.set chunkIdx (chunkSet bw cs c wordIdx v) }
  else pw

/-- Convert to a flat list of `Fin (2 ^ bw)` values. -/
def toFinList (pw : KPackedWords bw cs) : List (Fin (2 ^ bw)) :=
  List.range pw.size |>.map pw.get

end KPackedWords

/-! ## KWord64Packed: two UInt64 per 128-bit chunk

This demonstrates the genuine multiword case: `bitWidth = 64`, `chunkSize = 2`.
Each chunk is `Fin (2 ^ 128)`, a two-limb GMP integer.  Kernel evaluation is
slower than single-limb (64-bit) chunks but still tractable for small sequences.

Word layout in a 128-bit chunk (little-endian within the chunk):
- Word 0 occupies bits 0–63 (lower half)
- Word 1 occupies bits 64–127 (upper half)

**Nat bit-cost example**: a sequence of 4 UInt64 words stored as 2 chunks of
`Fin (2 ^ 128)` requires two 2-limb GMP bignums.  `get` on word 0 requires
`chunk.val >>> 0 % 2^64`, which GMP computes in one operation.  Kernel evaluation
of a small `decide +kernel` example (see `Pack/Tests.lean`) is tractable.
-/
abbrev KWord64Packed := KPackedWords 64 2

/-! ## Reference view: `KWord64Packed` ↔ `KTokens UInt64`

Conversion for correctness proofs. `fin64ToUInt64` and `uint64ToFin64` are
the two-way bijections used in the correctness theorems in `Pack/Thms.lean`. -/

/-- `Fin (2 ^ 64)` → `UInt64` (truncation-free: bounds match). -/
def fin64ToUInt64 (x : Fin (2 ^ 64)) : UInt64 :=
  UInt64.ofNat x.val

/-- `UInt64` → `Fin (2 ^ 64)`. -/
def uint64ToFin64 (x : UInt64) : Fin (2 ^ 64) :=
  ⟨x.toNat, UInt64.toNat_lt x⟩

/-- Convert a `KWord64Packed` to the reference `KTokens UInt64`. -/
def toRefKWord64 (pw : KWord64Packed) : KTokens UInt64 :=
  KTokens.ofList (pw.toFinList.map fin64ToUInt64)

/-! ## Small constructors for examples and tests

These build `KPackedWords` from explicit inputs without going through the full
`ofFinList` machinery. They are used in `Pack/Tests.lean`. -/

/-- Build a one-chunk `KWord64Packed` from two UInt64 words.
Both words are packed into one `Fin (2 ^ 128)` chunk. -/
def kword64PackedPair (a b : UInt64) : KWord64Packed :=
  let va := a.toNat
  let vb := b.toNat
  let packed : Nat := va + vb * 2 ^ 64
  {
    size     := 2
    chunks   := [⟨packed % 2 ^ 128, Nat.mod_lt _ (by norm_num)⟩]
    lastFill := 2
    sizePos  := by norm_num
    lastFillPos := by norm_num
    lastFillBound := le_refl 2
    numChunks_eq := by norm_num
    lastFill_eq  := by norm_num
  }

/-- Build a two-chunk `KWord64Packed` from four UInt64 words.
Words 0,1 go into chunk 0 and words 2,3 go into chunk 1. -/
def kword64PackedQuad (a b c d : UInt64) : KWord64Packed :=
  let ch0 : Nat := a.toNat + b.toNat * 2 ^ 64
  let ch1 : Nat := c.toNat + d.toNat * 2 ^ 64
  {
    size     := 4
    chunks   := [⟨ch0 % 2 ^ 128, Nat.mod_lt _ (by norm_num)⟩,
                 ⟨ch1 % 2 ^ 128, Nat.mod_lt _ (by norm_num)⟩]
    lastFill := 2
    sizePos  := by norm_num
    lastFillPos := by norm_num
    lastFillBound := le_refl 2
    numChunks_eq := by norm_num
    lastFill_eq  := by norm_num
  }

end Silmaril.Words.Pack
