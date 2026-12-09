module

public import Silmaril.Crypto.Blake3.Wide.Defs
public import Silmaril.Prelude.Sector.Page.Defs
public import Silmaril.Prelude.CacheLine.Defs
public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.PackedNat.Sector.Defs

/-! # `compress1024`: one full 1024-byte BLAKE3 chunk in the kernel

`chunk16 root chunk b0 … b15` compresses one **full** 1024-byte chunk given as its sixteen 64-byte
blocks. The entry points differ only in where the blocks come from; every one of them keeps the
bytes in **stream order**, little-endian:

| Entry point | Input | Block `t` |
|---|---|---|
| `compress1024` | one `Nat` `v` (byte `i` is `v / 256 ^ i % 256`; the `KBytes` leaf form) | `v >>> 512 t` |
| `compress1024Packed` | one `Packed8192` (the canonical bounded 8192-bit chunk) | `val >>> 512 t` |
| `compress1024Split` | one `Packed8192`, split by `Packed8192.toSectors` | as `compress1024Sectors` |
| `compress1024Div` | one `Nat`, arithmetic form | `v / 2 ^ (512 t) % 2 ^ 512` |
| `compress1024Sectors`, `compress1024Page` | two `Sector`s, bytes `0 … 511` then `512 … 1023` | from `s0` for `t < 8`, else from `s1` (never joined) |
| `compress1024Words32` | 32 `O256` arguments (32 bytes each, little-endian) | `pair w_(2t) w_(2t+1)` |
| `compress1024Words` | `Vector O256 32` | read front to back, two words at a time |
| `compress1024Blocks` | `Vector (O256 × O256) 16` (sixteen 64-byte blocks) | read front to back |
| `compress1024Tree` | `WordTree`, a balanced tree of 32 words | four projections per block |
| `compress1024Lines16` | sixteen `CacheLine`s (64-byte bounded `Nat`s) | `l_t.val` |
| `compress1024Lines` | `Vector CacheLine 16` | read front to back |

**One core, thin adapters.** The core is `compress1024` on a `Nat`. The 8192-bit entry points
(`compress1024Packed`, `compress1024Split`) are adapters on `main`'s canonical `Packed8192` that read
only `.val` or the canonical `toSectors`. This module defines no 8192-bit type of its own, and
these adapters follow the canonical concrete fixed-width name if it changes.

* `root = false`: the chunk's **chaining value**, with chunk counter `chunk`, for use as a leaf of
  a larger tree.
* `root = true`: the **root output** of a one-chunk input. Blocks `0 … 14` use counter `chunk`,
  and the last block uses counter `0` and the ROOT flag, as in `Swar.chunkOutputNat true`. For a
  real one-chunk BLAKE3 input the counter is `0`; its first 32 bytes, little-endian, are the hash.
  A ROOT output cannot be made from a chaining value: the last block must be recompressed.

The result is the packed 256-bit output, word `i` at bits `[32 i, 32 i + 32)`.

**Evaluation.** The sixteen block compressions are inherently sequential. Each is the SWAR
compression of #6961 at width 1 (rows of four 64-bit lanes), written for the kernel:
* every lane operation of a round is inlined with literal masks, so a round is one definition
  with no helper unfolding (`round`);
* the message permutation is applied by passing the sixteen words in permuted order to each
  of the seven rounds (`rounds`), so there is no message structure;
* lane rotation multiplies by `2^32 + 1` or `2^256 + 1`;
* the chaining value stays in row form between blocks.

The theorems (`Silmaril.Crypto.Blake3.Chunk1024.Thms`) prove `compress1024 root chunk v =
Swar.chunkOutputNat root chunk 1024 v` for all inputs, and hence the specification
`chunkOutput compress32` on the bytes `unpack 1024 v` or on any 1024-byte list.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Crypto.Blake3.Chunk1024

open Swar (Rows)

/-- One round on rows `a b c d` (four 32-bit lanes in 64-bit slots), message words `w0 … w15`:
`G` on the columns, then on the diagonals. The literals are the lane mask
`0xffffffff00000000…` (low 32 bits of each 64-bit slot), `2^256 + 1` and `2^256 - 1` (lane rotation
of a row: multiply, shift by 64 bits per lane, mask). They are written out rather than `let`-bound:
a `let` costs the kernel one more substitution into the rest of the round. -/
def round (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Rows :=
  -- columns
  let a1 := Nat.land (Nat.add (Nat.add a b) (Nat.add w0 (Nat.shiftLeft (Nat.add w2 (Nat.shiftLeft (Nat.add w4 (Nat.shiftLeft w6 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d a1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c1 := Nat.land (Nat.add c d1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b c1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let a1' := Nat.land (Nat.add (Nat.add a1 b1) (Nat.add w1 (Nat.shiftLeft (Nat.add w3 (Nat.shiftLeft (Nat.add w5 (Nat.shiftLeft w7 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d1' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d1 a1') 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c1' := Nat.land (Nat.add c1 d1') 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b1' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b1 c1') 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  -- diagonals: rotate rows `b c d` by one, two, three lanes
  let b2 := (Nat.land (Nat.shiftRight (Nat.mul b1' 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let c2 := (Nat.land (Nat.shiftRight (Nat.mul c1' 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let d2 := (Nat.land (Nat.shiftRight (Nat.mul d1' 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let a3 := Nat.land (Nat.add (Nat.add a1' b2) (Nat.add w8 (Nat.shiftLeft (Nat.add w10 (Nat.shiftLeft (Nat.add w12 (Nat.shiftLeft w14 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d3 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d2 a3) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c3 := Nat.land (Nat.add c2 d3) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b3 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b2 c3) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let a3' := Nat.land (Nat.add (Nat.add a3 b3) (Nat.add w9 (Nat.shiftLeft (Nat.add w11 (Nat.shiftLeft (Nat.add w13 (Nat.shiftLeft w15 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let d3' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d3 a3') 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let c3' := Nat.land (Nat.add c3 d3') 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let b3' := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b3 c3') 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  ⟨a3', (Nat.land (Nat.shiftRight (Nat.mul b3' 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul c3' 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul d3' 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩

/-- The seven rounds; round `r` reads the words through the `r`-th power of the message
permutation. -/
def rounds (r : Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Rows :=
  let r := round r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := round r.a r.b r.c r.d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := round r.a r.b r.c r.d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := round r.a r.b r.c r.d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := round r.a r.b r.c r.d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := round r.a r.b r.c r.d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  round r.a r.b r.c r.d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

/-- `iv[0..4]` as a row. -/
def ivA : Nat := 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667

/-- `iv[4..8]` as a row. -/
def ivB : Nat := 0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f

/-- One block compression: chaining-value rows `a b`, `d` row (counter, length, flags), block
words `0 … 16` of `blk`. Returns the output chaining value as rows `(a ^^^ c, b ^^^ d)`. -/
def step (a b d blk : Nat) : Rows :=
  let r := rounds ⟨a, b, ivA, d⟩ (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-- **The core.** Sixteen chained block compressions of one full chunk, the blocks given as
sixteen numbers (block `t` is words `0 … 16` of `b_t`; higher words are ignored), in a fixed
straight-line sequence. `root = false` gives the chaining value with chunk counter `chunk`;
`root = true` the root output of a one-chunk input (last block: counter `0`, ROOT). Every entry
point below only says where the sixteen blocks come from. -/
def chunk16 (root : Bool) (chunk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat) : Nat :=
  let d := Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0
  -- block 0: CHUNK_START
  let r := step ivA ivB (Nat.add d (Nat.shiftLeft 1 192)) b0
  -- blocks 1 … 14: no flags
  let r := step r.a r.b d b1
  let r := step r.a r.b d b2
  let r := step r.a r.b d b3
  let r := step r.a r.b d b4
  let r := step r.a r.b d b5
  let r := step r.a r.b d b6
  let r := step r.a r.b d b7
  let r := step r.a r.b d b8
  let r := step r.a r.b d b9
  let r := step r.a r.b d b10
  let r := step r.a r.b d b11
  let r := step r.a r.b d b12
  let r := step r.a r.b d b13
  let r := step r.a r.b d b14
  -- block 15: CHUNK_END, and ROOT with counter 0 for a root output
  let r := step r.a r.b (if root then Swar.gather 0 0 64 10 else Nat.add d (Nat.shiftLeft 2 192)) b15
  Wide.pack r.a r.b

/-! ## Entry points -/

/-- One full 1024-byte chunk held as one little-endian `Nat` `v` (byte `i` is `v / 256 ^ i % 256`):
its chaining value (`root = false`, chunk counter `chunk`), or the root output of a one-chunk input
(`root = true`). Block `t` is `v >>> 512 t`. -/
def compress1024 (root : Bool) (chunk v : Nat) : Nat :=
  chunk16 root chunk v (Nat.shiftRight v 512) (Nat.shiftRight v 1024) (Nat.shiftRight v 1536) (Nat.shiftRight v 2048) (Nat.shiftRight v 2560) (Nat.shiftRight v 3072) (Nat.shiftRight v 3584) (Nat.shiftRight v 4096) (Nat.shiftRight v 4608) (Nat.shiftRight v 5120) (Nat.shiftRight v 5632) (Nat.shiftRight v 6144) (Nat.shiftRight v 6656) (Nat.shiftRight v 7168) (Nat.shiftRight v 7680)

/-- The chunk as **one** bounded 8192-bit number, the canonical `Packed8192`
(`Silmaril.PackedNat 8192`): `compress1024` on its value. Block `t` is `val >>> 512 t`, a
constant right shift; the block's high bits are never masked off because compression reads
only words `0 … 16` of each block. -/
def compress1024Packed (root : Bool) (chunk : Nat) (c : Packed8192) : Nat :=
  compress1024 root chunk c.val

/-- The same chunk function written with `/` and `%` by powers of two (block `t` is
`v / 2 ^ (512 t) % 2 ^ 512`). This is the arithmetic form for symbolic reasoning;
`compress1024Div_eq` proves it equal to `compress1024`, and `bench1024.py` measures both. -/
def compress1024Div (root : Bool) (chunk v : Nat) : Nat :=
  chunk16 root chunk (v % 2 ^ 512) (v / 2 ^ 512 % 2 ^ 512) (v / 2 ^ 1024 % 2 ^ 512) (v / 2 ^ 1536 % 2 ^ 512) (v / 2 ^ 2048 % 2 ^ 512) (v / 2 ^ 2560 % 2 ^ 512) (v / 2 ^ 3072 % 2 ^ 512) (v / 2 ^ 3584 % 2 ^ 512) (v / 2 ^ 4096 % 2 ^ 512) (v / 2 ^ 4608 % 2 ^ 512) (v / 2 ^ 5120 % 2 ^ 512) (v / 2 ^ 5632 % 2 ^ 512) (v / 2 ^ 6144 % 2 ^ 512) (v / 2 ^ 6656 % 2 ^ 512) (v / 2 ^ 7168 % 2 ^ 512) (v / 2 ^ 7680 % 2 ^ 512)

/-- The chunk as two 512-byte sectors in stream order (`s0` = bytes `0 … 511`). Blocks `0 … 7`
come from `s0`, blocks `8 … 15` from `s1`; the sectors are never joined. -/
def compress1024Sectors (root : Bool) (chunk : Nat) (s0 s1 : Sector) : Nat :=
  chunk16 root chunk s0.val (Nat.shiftRight s0.val 512) (Nat.shiftRight s0.val 1024) (Nat.shiftRight s0.val 1536) (Nat.shiftRight s0.val 2048) (Nat.shiftRight s0.val 2560) (Nat.shiftRight s0.val 3072) (Nat.shiftRight s0.val 3584) s1.val (Nat.shiftRight s1.val 512) (Nat.shiftRight s1.val 1024) (Nat.shiftRight s1.val 1536) (Nat.shiftRight s1.val 2048) (Nat.shiftRight s1.val 2560) (Nat.shiftRight s1.val 3072) (Nat.shiftRight s1.val 3584)

/-- The chunk as a `Blake3Page` (two sectors, stream order). -/
def compress1024Page (root : Bool) (chunk : Nat) (p : Blake3Page) : Nat :=
  compress1024Sectors root chunk p.first p.second

/-- The one-number chunk split into its two sectors with the canonical
`Packed8192.toSectors` (low sector `val &&& mask 4096`, high sector `val >>> 4096`, no mask),
then the two-sector path. `compress1024Split_eq` proves it equal to `compress1024Packed`;
`compress1024Packed_ofSectors` is the inverse direction (concatenation, `ofSectors`). -/
def compress1024Split (root : Bool) (chunk : Nat) (c : Packed8192) : Nat :=
  compress1024Sectors root chunk c.toSectors.1 c.toSectors.2

/-- A 64-byte block from two 32-byte words in stream order (`lo` = the first 32 bytes; each word
little-endian, as `O256` holds a digest). -/
def pair (lo hi : O256) : Nat := Nat.add lo.toNat (Nat.shiftLeft hi.toNat 256)

/-- The chunk as 32 `O256` words in stream order, as fixed arguments: word `k` holds bytes
`32 k … 32 k + 31` little-endian. Block `t` is the adjacent pair `w_(2t), w_(2t+1)`. -/
def compress1024Words32 (root : Bool) (chunk : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 : O256) : Nat :=
  chunk16 root chunk (pair w0 w1) (pair w2 w3) (pair w4 w5) (pair w6 w7) (pair w8 w9) (pair w10 w11) (pair w12 w13) (pair w14 w15) (pair w16 w17) (pair w18 w19) (pair w20 w21) (pair w22 w23) (pair w24 w25) (pair w26 w27) (pair w28 w29) (pair w30 w31)

/-- Two elements off the front of a list, as one block. -/
def peel2 : List O256 → Nat × List O256
  | a :: b :: rest => (pair a b, rest)
  | _ => (0, [])

/-- The chunk as `Vector O256 32` in stream order. The vector is read front to back two words
at a time (`peel2`): indexing a vector costs the kernel a list walk per access. -/
def compress1024Words (root : Bool) (chunk : Nat) (ws : Vector O256 32) : Nat :=
  let p0 := peel2 ws.toList
  let p1 := peel2 p0.2
  let p2 := peel2 p1.2
  let p3 := peel2 p2.2
  let p4 := peel2 p3.2
  let p5 := peel2 p4.2
  let p6 := peel2 p5.2
  let p7 := peel2 p6.2
  let p8 := peel2 p7.2
  let p9 := peel2 p8.2
  let p10 := peel2 p9.2
  let p11 := peel2 p10.2
  let p12 := peel2 p11.2
  let p13 := peel2 p12.2
  let p14 := peel2 p13.2
  let p15 := peel2 p14.2
  chunk16 root chunk p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1 p10.1 p11.1 p12.1 p13.1 p14.1 p15.1

/-- One block from the front of a list of word pairs. -/
def peel1 : List (O256 × O256) → Nat × List (O256 × O256)
  | (a, b) :: rest => (pair a b, rest)
  | _ => (0, [])

/-- The chunk as sixteen 64-byte blocks, each a pair of `O256` words, in stream order. -/
def compress1024Blocks (root : Bool) (chunk : Nat) (bs : Vector (O256 × O256) 16) : Nat :=
  let p0 := peel1 bs.toList
  let p1 := peel1 p0.2
  let p2 := peel1 p1.2
  let p3 := peel1 p2.2
  let p4 := peel1 p3.2
  let p5 := peel1 p4.2
  let p6 := peel1 p5.2
  let p7 := peel1 p6.2
  let p8 := peel1 p7.2
  let p9 := peel1 p8.2
  let p10 := peel1 p9.2
  let p11 := peel1 p10.2
  let p12 := peel1 p11.2
  let p13 := peel1 p12.2
  let p14 := peel1 p13.2
  let p15 := peel1 p14.2
  chunk16 root chunk p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1 p10.1 p11.1 p12.1 p13.1 p14.1 p15.1

/-- A balanced binary tree of 32 `O256` words: `WordPair` is one 64-byte block (two words); four
more levels of pairs give the sixteen blocks, left before right (stream order). -/
abbrev WordPair := O256 × O256

abbrev WordTree := (((WordPair × WordPair) × (WordPair × WordPair)) × ((WordPair × WordPair) × (WordPair × WordPair))) ×
  (((WordPair × WordPair) × (WordPair × WordPair)) × ((WordPair × WordPair) × (WordPair × WordPair)))

/-- The words of a `WordTree` in stream order. -/
def WordTree.words (t : WordTree) : List O256 :=
  [t.1.1.1.1.1, t.1.1.1.1.2, t.1.1.1.2.1, t.1.1.1.2.2, t.1.1.2.1.1, t.1.1.2.1.2, t.1.1.2.2.1, t.1.1.2.2.2, t.1.2.1.1.1, t.1.2.1.1.2, t.1.2.1.2.1, t.1.2.1.2.2, t.1.2.2.1.1, t.1.2.2.1.2, t.1.2.2.2.1, t.1.2.2.2.2, t.2.1.1.1.1, t.2.1.1.1.2, t.2.1.1.2.1, t.2.1.1.2.2, t.2.1.2.1.1, t.2.1.2.1.2, t.2.1.2.2.1, t.2.1.2.2.2, t.2.2.1.1.1, t.2.2.1.1.2, t.2.2.1.2.1, t.2.2.1.2.2, t.2.2.2.1.1, t.2.2.2.1.2, t.2.2.2.2.1, t.2.2.2.2.2]

/-- The chunk as a balanced tree of words: each block is read by four projections. -/
def compress1024Tree (root : Bool) (chunk : Nat) (t : WordTree) : Nat :=
  chunk16 root chunk (pair t.1.1.1.1.1 t.1.1.1.1.2) (pair t.1.1.1.2.1 t.1.1.1.2.2) (pair t.1.1.2.1.1 t.1.1.2.1.2) (pair t.1.1.2.2.1 t.1.1.2.2.2) (pair t.1.2.1.1.1 t.1.2.1.1.2) (pair t.1.2.1.2.1 t.1.2.1.2.2) (pair t.1.2.2.1.1 t.1.2.2.1.2) (pair t.1.2.2.2.1 t.1.2.2.2.2) (pair t.2.1.1.1.1 t.2.1.1.1.2) (pair t.2.1.1.2.1 t.2.1.1.2.2) (pair t.2.1.2.1.1 t.2.1.2.1.2) (pair t.2.1.2.2.1 t.2.1.2.2.2) (pair t.2.2.1.1.1 t.2.2.1.1.2) (pair t.2.2.1.2.1 t.2.2.1.2.2) (pair t.2.2.2.1.1 t.2.2.2.1.2) (pair t.2.2.2.2.1 t.2.2.2.2.2)

/-- The chunk as sixteen 64-byte blocks, each a `CacheLine` (one bounded `Nat`, `val < 2 ^ 512`),
in stream order, as fixed arguments. Block `t` is `l_t.val` directly: no halves are rebuilt. -/
def compress1024Lines16 (root : Bool) (chunk : Nat) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : CacheLine) : Nat :=
  chunk16 root chunk l0.val l1.val l2.val l3.val l4.val l5.val l6.val l7.val l8.val l9.val l10.val l11.val l12.val l13.val l14.val l15.val

/-- One block from the front of a list of cache lines. -/
def peelLine : List CacheLine → Nat × List CacheLine
  | l :: rest => (l.val, rest)
  | [] => (0, [])

/-- The chunk as `Vector CacheLine 16` in stream order, read front to back. -/
def compress1024Lines (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) : Nat :=
  let p0 := peelLine ls.toList
  let p1 := peelLine p0.2
  let p2 := peelLine p1.2
  let p3 := peelLine p2.2
  let p4 := peelLine p3.2
  let p5 := peelLine p4.2
  let p6 := peelLine p5.2
  let p7 := peelLine p6.2
  let p8 := peelLine p7.2
  let p9 := peelLine p8.2
  let p10 := peelLine p9.2
  let p11 := peelLine p10.2
  let p12 := peelLine p11.2
  let p13 := peelLine p12.2
  let p14 := peelLine p13.2
  let p15 := peelLine p14.2
  chunk16 root chunk p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1 p10.1 p11.1 p12.1 p13.1 p14.1 p15.1

/-! ## Reference views (specification side; not on the hot path) -/

/-- The little-endian value of words in stream order: `w_0 + 2^256 w_1 + …`. -/
def wordsVal : List O256 → Nat
  | [] => 0
  | w :: ws => Nat.add w.toNat (Nat.mul (2 ^ 256) (wordsVal ws))

/-- The little-endian value of cache lines in stream order: `l_0.val + 2^512 l_1.val + …`. -/
def linesVal : List CacheLine → Nat
  | [] => 0
  | l :: ls => Nat.add l.val (Nat.mul (2 ^ 512) (linesVal ls))

/-- The bytes of cache lines in stream order. -/
def linesBytes (ls : List CacheLine) : List UInt8 := (ls.map CacheLine.toListLE).flatten

/-- The bytes of words in stream order (each word little-endian). -/
def wordsBytes (ws : List O256) : List UInt8 := (ws.map fun w => KBytes.unpack 32 w.toNat).flatten

end Silmaril.Crypto.Blake3.Chunk1024
