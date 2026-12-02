module

public import Silmaril.Crypto.Blake3.O256.Defs
public import Silmaril.Crypto.Blake3.Fold.Defs
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # Kernel-efficient BLAKE3 compression (SWAR on `Nat`)

`compressNat` is BLAKE3 compression written for the Lean kernel. The kernel evaluates `Nat`
literals with GMP (`Nat.add`, `Nat.land`, `Nat.xor`, `Nat.lor`, `Nat.shiftLeft`,
`Nat.shiftRight`, `Nat.mod`), so the cost of a reduction is mostly the number of such operations
and the definitions unfolded around them, not the width of the numbers. `compressNat` therefore
packs the state the way SIMD implementations do:

* The 16-word state is four **rows** `a b c d`. Each row is one `Nat` holding four 32-bit lanes,
  lane `i` in bits `[64 i, 64 i + 32)` (a 32-bit gap above each lane absorbs carries).
* A column step runs the BLAKE3 `G` function on the four columns at once. Additions are one
  `Nat.add` and one mask (`laneMask`). A rotation is `((x + x <<< 32) >>> n) &&& laneMask`: each
  lane and its copy occupy disjoint bits of the lane's 64-bit slot.
* Diagonal steps rotate rows `b`, `c` and `d` by one, two and three lanes (`laneRot`) and back.
* The message is kept as sixteen 32-bit words (`Msg`); `Msg.permute` is the BLAKE3 message
  permutation and `gather` builds the four-lane message vector of each step.

All functions here use the `Nat` primitives by name (not `+` or `&&&`) so that the kernel does not
unfold instances on every operation.

**Boundary.** Chaining values are `O256` (`Silmaril.Crypto.Blake3.O256`): word `i` at bits
`[32 i, 32 i + 32)`, so the two packed 128-bit halves of a CV are directly rows `a` and `b`
(`spread`), and the output `(a ^^^ c, b ^^^ d)` is packed back (`lane`, `pack8`). A block is a
`BitVec 512` with word `i` at bits `[32 i, 32 i + 32)` (`blockBits`, inverse `blockWords`).
`compressO256` keeps every argument of the compression (chaining value, block words, counter,
block length, flags). `compressSwar : Input → CV` is the drop-in backend for every function
parameterized by `compress` (`Silmaril.Crypto.Blake3.Fold`); it packs `Nat`s directly
(`cvNat`, `blockNat`, `cvOfNat`) because the `O256` conversions cost the kernel more than the
compression itself.

**Chunks and parents.** `chunkOutputNat` compresses a chunk given as a little-endian `Nat` and its
length (the form of a `KBytes` leaf), and `parentNat` a parent of two packed chaining values;
`chunkCVSwar` and `parentCVSwar` are their `O256` forms for `cvFold` and `rootOutput`. `hashSwar`
is `hashFold` with these on the same left-balanced chunk tree.

The theorems (`Silmaril.Crypto.Blake3.Swar.Thms`) prove each of these equal to the specification
`compress32` for every input.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Swar

/-! ## Lane arithmetic -/

/-- The low 32 bits of each of the four 64-bit slots. -/
def laneMask : Nat := 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF

/-- Four slots: `2 ^ 256 - 1`. -/
def rowMask : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

/-- Lane-wise `x + y` modulo `2 ^ 32`. -/
def add2 (x y : Nat) : Nat := Nat.land (Nat.add x y) laneMask

/-- Lane-wise `x + y + z` modulo `2 ^ 32`. -/
def add3 (x y z : Nat) : Nat := Nat.land (Nat.add (Nat.add x y) z) laneMask

/-- Lane-wise rotation right by `n` (for `n < 32`). -/
def rotr (x n : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add x (Nat.shiftLeft x 32)) n) laneMask

/-- Lane `i` of the result is lane `i + k` (mod 4) of `x`. -/
def laneRot (x k : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add x (Nat.shiftLeft x 256)) (64 * k)) rowMask

/-- Four words as four lanes. -/
def gather (w x y z : Nat) : Nat :=
  Nat.add w (Nat.shiftLeft (Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z 64)) 64)) 64)

/-- Word `i` of a packed value (bits `[32 i, 32 i + 32)`). -/
def word (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (32 * i)) 4294967296

/-- Lane `i` of a row (bits `[64 i, 64 i + 32)`). -/
def lane (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (64 * i)) 4294967296

/-- Words `0..4` of a packed value as four lanes. -/
def spread (x : Nat) : Nat := gather (word x 0) (word x 1) (word x 2) (word x 3)

/-- Eight 32-bit words packed contiguously, word `i` at bits `[32 i, 32 i + 32)`. -/
def pack8 (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Nat :=
  Nat.add w0 (Nat.shiftLeft (Nat.add w1 (Nat.shiftLeft (Nat.add w2 (Nat.shiftLeft (Nat.add w3
    (Nat.shiftLeft (Nat.add w4 (Nat.shiftLeft (Nat.add w5 (Nat.shiftLeft (Nat.add w6
      (Nat.shiftLeft w7 32)) 32)) 32)) 32)) 32)) 32)) 32)

/-! ## Compression -/

/-- The state as four rows of four lanes. -/
structure Rows where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- The sixteen message words. -/
structure Msg where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  m8 : Nat
  m9 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat

/-- The BLAKE3 message permutation `2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8`. -/
def Msg.permute (m : Msg) : Msg :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13, m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15,
    m.m8⟩

/-- The words of a 512-bit block. -/
def Msg.ofNat (m : Nat) : Msg :=
  ⟨word m 0, word m 1, word m 2, word m 3, word m 4, word m 5, word m 6, word m 7,
    word m 8, word m 9, word m 10, word m 11, word m 12, word m 13, word m 14, word m 15⟩

/-- The `G` function on all four lanes. -/
def g (r : Rows) (mx my : Nat) : Rows :=
  let a := add3 r.a r.b mx
  let d := rotr (Nat.xor r.d a) 16
  let c := add2 r.c d
  let b := rotr (Nat.xor r.b c) 12
  let a := add3 a b my
  let d := rotr (Nat.xor d a) 8
  let c := add2 c d
  let b := rotr (Nat.xor b c) 7
  ⟨a, b, c, d⟩

/-- One round: a column step, then a diagonal step between lane rotations. -/
def round (r : Rows) (m : Msg) : Rows :=
  let r := g r (gather m.m0 m.m2 m.m4 m.m6) (gather m.m1 m.m3 m.m5 m.m7)
  let r := g ⟨r.a, laneRot r.b 1, laneRot r.c 2, laneRot r.d 3⟩
    (gather m.m8 m.m10 m.m12 m.m14) (gather m.m9 m.m11 m.m13 m.m15)
  ⟨r.a, laneRot r.b 3, laneRot r.c 2, laneRot r.d 1⟩

/-- `iv[0..4]` as four lanes. -/
def ivRow : Nat := 0x00000000A54FF53A000000003C6EF37200000000BB67AE85000000006A09E667

/-- The initial rows: chaining value, `iv[0..4]`, counter, block length and flags. -/
def initRows (cv counter blockLen flags : Nat) : Rows :=
  ⟨spread cv, spread (Nat.shiftRight cv 128), ivRow,
    gather (word counter 0) (word counter 1) (word blockLen 0) (word flags 0)⟩

/-- The seven rounds. -/
def rounds (r : Rows) (m : Msg) : Rows :=
  let r := round r m
  let m := m.permute
  let r := round r m
  let m := m.permute
  let r := round r m
  let m := m.permute
  let r := round r m
  let m := m.permute
  let r := round r m
  let m := m.permute
  let r := round r m
  round r m.permute

/-- BLAKE3 compression on packed values: `cv` holds eight words, `block` sixteen words, word `i`
at bits `[32 i, 32 i + 32)`. The result is the packed first eight output words (the chaining
value). Higher bits of every argument are ignored. -/
def compressNat (cv block counter blockLen flags : Nat) : Nat :=
  let r := rounds (initRows cv counter blockLen flags) (Msg.ofNat block)
  let lo := Nat.xor r.a r.c
  let hi := Nat.xor r.b r.d
  pack8 (lane lo 0) (lane lo 1) (lane lo 2) (lane lo 3) (lane hi 0) (lane hi 1) (lane hi 2) (lane hi 3)

/-- A block as a 512-bit value, word `i` at bits `[32 i, 32 i + 32)`: the high half (words
`8..16`) and the low half (words `0..8`) are each packed as an `O256`. -/
def blockBits (block : Block) : BitVec 512 :=
  CV.toO256 #v[block[8], block[9], block[10], block[11], block[12], block[13], block[14], block[15]]
    ++ CV.toO256 #v[block[0], block[1], block[2], block[3], block[4], block[5], block[6], block[7]]

/-- The sixteen words of a 512-bit block (the inverse of `blockBits`). -/
def blockWords (block : BitVec 512) : Block :=
  Vector.ofFn fun i : Fin 16 => UInt32.ofBitVec (block.extractLsb' (32 * i.val) 32)

/-- BLAKE3 compression with an `O256` chaining value and output. -/
def compressO256 (cv : O256) (block : BitVec 512) (counter : UInt64) (blockLen flags : UInt32) :
    O256 :=
  BitVec.ofNat 256 (compressNat cv.toNat block.toNat counter.toNat blockLen.toNat flags.toNat)

/-- The packed words of a chaining value (the `Nat` of `CV.toO256`). -/
def cvNat (cv : CV) : Nat :=
  pack8 cv[0].toNat cv[1].toNat cv[2].toNat cv[3].toNat cv[4].toNat cv[5].toNat cv[6].toNat
    cv[7].toNat

/-- The packed words of a block (the `Nat` of `blockBits`). -/
def blockNat (block : Block) : Nat :=
  Nat.add (pack8 block[0].toNat block[1].toNat block[2].toNat block[3].toNat block[4].toNat
      block[5].toNat block[6].toNat block[7].toNat)
    (Nat.shiftLeft (pack8 block[8].toNat block[9].toNat block[10].toNat block[11].toNat
      block[12].toNat block[13].toNat block[14].toNat block[15].toNat) 256)

/-- The eight words of a packed chaining value. -/
def cvOfNat (x : Nat) : CV :=
  #v[UInt32.ofNat (word x 0), UInt32.ofNat (word x 1), UInt32.ofNat (word x 2),
    UInt32.ofNat (word x 3), UInt32.ofNat (word x 4), UInt32.ofNat (word x 5),
    UInt32.ofNat (word x 6), UInt32.ofNat (word x 7)]

/-- The `Input → CV` backend. It packs and unpacks `Nat`s directly: going through `O256`
(`BitVec` appends, `Vector.ofFn`) costs the kernel more than the compression. -/
def compressSwar (input : Input) : CV :=
  cvOfNat (compressNat (cvNat input.cv) (blockNat input.block) input.counter.toNat
    input.blockLen.toNat input.flags.toNat)

/-! ## Chunks and parents on packed values -/

/-- The packed IV. -/
def ivNat : Nat := 0x5BE0CD191F83D9AB9B05688C510E527FA54FF53A3C6EF372BB67AE856A09E667

/-- The blocks of a chunk, compressed in sequence: `val` holds the remaining `len` bytes
little-endian (`val < 2 ^ (8 * len)`), `more` counts the non-final blocks. Mirrors `chunkChain`. -/
def chunkChainNat (root : Bool) (chunk : Nat) : Nat → Bool → Nat → Nat → Nat → Nat
  | 0, first, cv, len, val =>
    compressNat cv val (if root then 0 else chunk) len
      (Nat.add (Nat.add (if first then 1 else 0) 2) (if root then 8 else 0))
  | more + 1, first, cv, len, val =>
    chunkChainNat root chunk more false
      (compressNat cv (Nat.mod val (2 ^ 512)) chunk (Nat.min len 64) (if first then 1 else 0))
      (Nat.sub len 64) (Nat.shiftRight val 512)

/-- A chunk's chaining value (`root = false`) or root output (`root = true`), for a chunk of
`len` bytes held little-endian in `val` (byte `i` is `val / 256 ^ i % 256`; higher digits are
ignored, as in a `KBytes` leaf). -/
def chunkOutputNat (root : Bool) (chunk len val : Nat) : Nat :=
  chunkChainNat root chunk ((len - 1) / 64) true ivNat len (Nat.mod val (2 ^ (8 * len)))

/-- A parent's chaining value (`root = false`) or root output (`root = true`). -/
def parentNat (root : Bool) (left right : Nat) : Nat :=
  compressNat ivNat (Nat.add left (Nat.shiftLeft right 256)) 0 64 (if root then 12 else 4)

/-- The chaining value of a chunk, as `O256`. -/
def chunkCVSwar (chunk : Chunk) : O256 :=
  BitVec.ofNat 256 (chunkOutputNat false chunk.index chunk.bytes.length (KBytes.leVal chunk.bytes))

/-- The non-root parent compression on `O256`. -/
def parentCVSwar (left right : O256) : O256 := BitVec.ofNat 256 (parentNat false left.toNat right.toNat)

/-- The root output of a chunk tree, with every compression done by `compressNat`. -/
def rootOutputSwar (tree : BinTree Chunk) : O256 :=
  tree.foldRoot
    (fun chunk => BitVec.ofNat 256
      (chunkOutputNat true chunk.index chunk.bytes.length (KBytes.leVal chunk.bytes)))
    (fun left right => BitVec.ofNat 256 (parentNat true left.toNat right.toNat))
    chunkCVSwar parentCVSwar

/-- The 32-byte BLAKE3 hash through the chunk tree, on packed values. -/
def hashSwar (bytes : Bytes) : Bytes := digestBytes (rootOutputSwar (chunkTree 1024 0 bytes)).toCV

end Silmaril.Crypto.Blake3.Swar
