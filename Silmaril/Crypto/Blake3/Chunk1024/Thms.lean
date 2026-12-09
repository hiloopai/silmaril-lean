module

public import Silmaril.Crypto.Blake3.Chunk1024.Defs
public import Silmaril.Crypto.Blake3.Swar.Thms
import Silmaril.Proofs.Crypto.Blake3.Chunk1024.Lines
public import Silmaril.Prelude.Sector.Page.Thms
public import Silmaril.Prelude.CacheLine.Thms
public import Silmaril.Prelude.PackedNat.Sector.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms

/-! # `compress1024` is BLAKE3 on one full chunk, for every input

Proofs are in `Silmaril.Proofs.Crypto.Blake3.Chunk1024.Compress`. The inlined round is
definitionally the proved wide round at width 1 (`Silmaril.Crypto.Blake3.Wide.stepW_eq`); the
sixteen blocks follow the specification chain and meet #6961's `Swar.chunkOutputNat`.

* `compress1024_eq`: `compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v`.
* `compress1024_unpack` (bytes of a packed `Nat`) and `compress1024_leVal` (any 1024-byte list):
  the specification `chunkOutput compress32` on those bytes, with chunk counter `chunk`; the
  chaining value for `root = false`, the root output for `root = true`.
* `hashSwar_eq_compress1024`, `hash_compress1024`: for a 1024-byte input, the BLAKE3 hash is the
  digest of `compress1024 true 0`.
* `chunk16_eq`: the shared core, for any sixteen blocks whose words are those of a stream value.
* Typed entry points, each against the same specification on its stream-order bytes, and against
  `compress1024` on its stream-order little-endian value:
  * two sectors / a page: bytes `s0.toListLE ++ s1.toListLE` (`compress1024Sectors_spec`,
    `compress1024Page_spec`), value `Blake3Page.toNat`;
  * 32 `O256` words (fixed arguments, `Vector O256 32`, sixteen pairs, balanced tree): bytes
    `wordsBytes` (each word's 32 bytes little-endian, words in order), value `wordsVal`.
  * sixteen `CacheLine`s (fixed arguments or `Vector CacheLine 16`): bytes `linesBytes` (each line's
    64 bytes, lines in order), value `linesVal`.
* `compress1024Page_eq_words`, `compress1024Lines_eq_page`, `compress1024Lines_eq_words`: any two
  of the three representations holding the same 1024 bytes give the same output;
  `compress1024Lines16_ofHalves`: packing each adjacent word pair into a line
  (`CacheLine.ofHalves`) gives the word entry point's output.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Crypto.Blake3.Chunk1024

open Silmaril.KBytes

/-- The fast path is #6961's numeric chunk function, for every root flag, counter and value. -/
theorem compress1024_eq (root : Bool) (chunk v : Nat) :
    compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v :=
  Proofs.Crypto.Blake3.Chunk1024.compress1024_eq root chunk v

/-- **Packed `Nat` input.** `v` stands for its low 1024 little-endian bytes `unpack 1024 v`
(byte `i` is `v / 256 ^ i % 256`). -/
theorem compress1024_unpack (root : Bool) (chunk v : Nat) :
    compress1024 root chunk v =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, unpack 1024 v⟩)).toNat := by
  rw [compress1024_eq, Swar.chunkOutputNat_unpack]

/-- **Byte input.** Any 1024-byte list, packed little-endian by `leVal`. -/
theorem compress1024_leVal (root : Bool) (chunk : Nat) (bytes : Bytes) (h : bytes.length = 1024) :
    compress1024 root chunk (leVal bytes) =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, bytes⟩)).toNat := by
  rw [compress1024_eq, ← h, Swar.chunkOutputNat_leVal]

/-- A 1024-byte input is one chunk: its hash is the digest of the root output with counter `0`. -/
theorem hashSwar_eq_compress1024 (bytes : Bytes) (h : bytes.length = 1024) :
    Swar.hashSwar bytes = digestBytes (O256.toCV (BitVec.ofNat 256 (compress1024 true 0 (leVal bytes)))) :=
  Proofs.Crypto.Blake3.Chunk1024.hashSwar_eq bytes h

/-- End to end against the relational specification `hash?`. -/
theorem hash_compress1024 (bytes : Bytes) (h : bytes.length = 1024) :
    hash? (some ∘ compress32) bytes =
      some (digestBytes (O256.toCV (BitVec.ofNat 256 (compress1024 true 0 (leVal bytes))))) := by
  rw [← hashSwar_eq_compress1024 bytes h]
  exact Swar.hash_hashSwar bytes (by rw [h]; decide)

/-! ## The core and the typed entry points -/

/-- **The core.** If block `t` has the words `16 t … 16 t + 15` of `V`, `chunk16` is
`Swar.chunkOutputNat` on `V`. -/
theorem chunk16_eq (root : Bool) (chunk V : Nat) (bl : Nat → Nat)
    (h : ∀ t < 16, ∀ i < 16, Swar.word (bl t) i = Swar.word V (16 * t + i)) :
    chunk16 root chunk (bl 0) (bl 1) (bl 2) (bl 3) (bl 4) (bl 5) (bl 6) (bl 7) (bl 8) (bl 9) (bl 10) (bl 11) (bl 12) (bl 13) (bl 14) (bl 15) =
      Swar.chunkOutputNat root chunk 1024 V :=
  Proofs.Crypto.Blake3.Chunk1024.chunk16_eq root chunk V bl h

/-- Two sectors are the chunk with value `Blake3Page.toNat ⟨s0, s1⟩ = s0.val + 2 ^ 4096 * s1.val`. -/
theorem compress1024Sectors_eq (root : Bool) (chunk : Nat) (s0 s1 : Sector) :
    compress1024Sectors root chunk s0 s1 = compress1024 root chunk (Blake3Page.toNat ⟨s0, s1⟩) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.sectors_eq, compress1024_eq]; rfl

/-- **Sectors, bytes.** The specification on the 1024 bytes `s0.toListLE ++ s1.toListLE`. -/
theorem compress1024Sectors_spec (root : Bool) (chunk : Nat) (s0 s1 : Sector) :
    compress1024Sectors root chunk s0 s1 =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, s0.toListLE ++ s1.toListLE⟩)).toNat := by
  rw [compress1024Sectors_eq, Blake3Page.toNat_eq_leVal,
    compress1024_leVal _ _ _ (Blake3Page.length_toListLE _)]
  rfl

theorem compress1024Page_spec (root : Bool) (chunk : Nat) (p : Blake3Page) :
    compress1024Page root chunk p = (CV.toO256 (chunkOutput compress32 root ⟨chunk, p.toListLE⟩)).toNat :=
  compress1024Sectors_spec root chunk p.first p.second

theorem compress1024Page_eq (root : Bool) (chunk : Nat) (p : Blake3Page) :
    compress1024Page root chunk p = compress1024 root chunk p.toNat :=
  compress1024Sectors_eq root chunk p.first p.second

theorem wordsBytes_spec (l : List O256) (h : l.length = 32) (root : Bool) (chunk : Nat) :
    compress1024 root chunk (wordsVal l) = (CV.toO256 (chunkOutput compress32 root ⟨chunk, wordsBytes l⟩)).toNat := by
  rw [← Proofs.Crypto.Blake3.Chunk1024.leVal_wordsBytes,
    compress1024_leVal _ _ _ (by rw [Proofs.Crypto.Blake3.Chunk1024.length_wordsBytes, h])]

/-- 32 words as fixed arguments are the chunk with value `wordsVal [w0, …, w31]`. -/
theorem compress1024Words32_eq (root : Bool) (chunk : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 : O256) :
    compress1024Words32 root chunk w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 = compress1024 root chunk (wordsVal [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31]) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.words32_eq, compress1024_eq]

/-- **Words, bytes.** The specification on the words' bytes in stream order. -/
theorem compress1024Words32_spec (root : Bool) (chunk : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 : O256) :
    compress1024Words32 root chunk w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, wordsBytes [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31]⟩)).toNat := by
  rw [compress1024Words32_eq, wordsBytes_spec _ rfl]

theorem compress1024Words_eq (root : Bool) (chunk : Nat) (ws : Vector O256 32) :
    compress1024Words root chunk ws = compress1024 root chunk (wordsVal ws.toList) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.words_eq_words32, compress1024Words32_eq,
    ← Proofs.Crypto.Blake3.Chunk1024.vector32_toList]

theorem compress1024Words_spec (root : Bool) (chunk : Nat) (ws : Vector O256 32) :
    compress1024Words root chunk ws =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, wordsBytes ws.toList⟩)).toNat := by
  rw [compress1024Words_eq, wordsBytes_spec _ (by simp)]

theorem compress1024Blocks_eq (root : Bool) (chunk : Nat) (bs : Vector (O256 × O256) 16) :
    compress1024Blocks root chunk bs =
      compress1024 root chunk (wordsVal (bs.toList.flatMap fun p => [p.1, p.2])) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.blocks_eq_words32, compress1024Words32_eq,
    Proofs.Crypto.Blake3.Chunk1024.blocks_words]

theorem compress1024Blocks_spec (root : Bool) (chunk : Nat) (bs : Vector (O256 × O256) 16) :
    compress1024Blocks root chunk bs =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, wordsBytes (bs.toList.flatMap fun p => [p.1, p.2])⟩)).toNat := by
  rw [compress1024Blocks_eq, wordsBytes_spec _ (by rw [← Proofs.Crypto.Blake3.Chunk1024.blocks_words]; rfl)]

theorem compress1024Tree_eq (root : Bool) (chunk : Nat) (t : WordTree) :
    compress1024Tree root chunk t = compress1024 root chunk (wordsVal t.words) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.tree_eq_words32, compress1024Words32_eq]; rfl

theorem compress1024Tree_spec (root : Bool) (chunk : Nat) (t : WordTree) :
    compress1024Tree root chunk t =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, wordsBytes t.words⟩)).toNat := by
  rw [compress1024Tree_eq, wordsBytes_spec _ rfl]

/-! ## Between representations -/

/-- A page and a word vector with the same 1024 bytes in stream order give the same output (CV or
ROOT, any counter). -/
theorem compress1024Page_eq_words (root : Bool) (chunk : Nat) (p : Blake3Page) (ws : Vector O256 32)
    (h : p.toListLE = wordsBytes ws.toList) :
    compress1024Page root chunk p = compress1024Words root chunk ws := by
  rw [compress1024Page_spec, compress1024Words_spec, h]

/-- The same, stated on values: `Blake3Page.toNat p = wordsVal ws.toList`. -/
theorem compress1024Page_eq_words_of_toNat (root : Bool) (chunk : Nat) (p : Blake3Page)
    (ws : Vector O256 32) (h : p.toNat = wordsVal ws.toList) :
    compress1024Page root chunk p = compress1024Words root chunk ws := by
  rw [compress1024Page_eq, compress1024Words_eq, h]

/-! ## Cache lines -/

theorem linesBytes_spec (l : List CacheLine) (h : l.length = 16) (root : Bool) (chunk : Nat) :
    compress1024 root chunk (linesVal l) = (CV.toO256 (chunkOutput compress32 root ⟨chunk, linesBytes l⟩)).toNat := by
  rw [← Proofs.Crypto.Blake3.Chunk1024.leVal_linesBytes,
    compress1024_leVal _ _ _ (by rw [Proofs.Crypto.Blake3.Chunk1024.length_linesBytes, h])]

/-- Sixteen lines as fixed arguments are the chunk with value `linesVal [l0, …, l15]`. -/
theorem compress1024Lines16_eq (root : Bool) (chunk : Nat) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : CacheLine) :
    compress1024Lines16 root chunk l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 = compress1024 root chunk (linesVal [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.lines16_eq, compress1024_eq]

/-- **Lines, bytes.** The specification on the lines' bytes in stream order. -/
theorem compress1024Lines16_spec (root : Bool) (chunk : Nat) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : CacheLine) :
    compress1024Lines16 root chunk l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, linesBytes [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]⟩)).toNat := by
  rw [compress1024Lines16_eq, linesBytes_spec _ rfl]

theorem compress1024Lines_eq (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) :
    compress1024Lines root chunk ls = compress1024 root chunk (linesVal ls.toList) := by
  rw [Proofs.Crypto.Blake3.Chunk1024.lines_eq_lines16, compress1024Lines16_eq,
    ← Proofs.Crypto.Blake3.Chunk1024.vector16_toList]

theorem compress1024Lines_spec (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) :
    compress1024Lines root chunk ls =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, linesBytes ls.toList⟩)).toNat := by
  rw [compress1024Lines_eq, linesBytes_spec _ (by simp)]

/-- Lines and a page with the same bytes give the same output. -/
theorem compress1024Lines_eq_page (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) (p : Blake3Page)
    (h : linesBytes ls.toList = p.toListLE) :
    compress1024Lines root chunk ls = compress1024Page root chunk p := by
  rw [compress1024Lines_spec, compress1024Page_spec, h]

/-- Lines and words with the same bytes give the same output. -/
theorem compress1024Lines_eq_words (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) (ws : Vector O256 32)
    (h : linesBytes ls.toList = wordsBytes ws.toList) :
    compress1024Lines root chunk ls = compress1024Words root chunk ws := by
  rw [compress1024Lines_spec, compress1024Words_spec, h]

/-- The same, stated on values (`linesVal = Blake3Page.toNat`). -/
theorem compress1024Lines_eq_page_of_toNat (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16)
    (p : Blake3Page) (h : linesVal ls.toList = p.toNat) :
    compress1024Lines root chunk ls = compress1024Page root chunk p := by
  rw [compress1024Lines_eq, compress1024Page_eq, h]

/-- **Two `O256` words per line.** Packing each adjacent pair with `CacheLine.ofHalves` (low word
first) and hashing the lines is hashing the words. -/
theorem compress1024Lines16_ofHalves (root : Bool) (chunk : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 : O256) :
    compress1024Lines16 root chunk (CacheLine.ofHalves w0 w1) (CacheLine.ofHalves w2 w3) (CacheLine.ofHalves w4 w5) (CacheLine.ofHalves w6 w7) (CacheLine.ofHalves w8 w9) (CacheLine.ofHalves w10 w11) (CacheLine.ofHalves w12 w13) (CacheLine.ofHalves w14 w15) (CacheLine.ofHalves w16 w17) (CacheLine.ofHalves w18 w19) (CacheLine.ofHalves w20 w21) (CacheLine.ofHalves w22 w23) (CacheLine.ofHalves w24 w25) (CacheLine.ofHalves w26 w27) (CacheLine.ofHalves w28 w29) (CacheLine.ofHalves w30 w31) = compress1024Words32 root chunk w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 := by
  rw [compress1024Lines16_spec, compress1024Words32_spec]
  congr 4
  simp [linesBytes, wordsBytes, CacheLine.toListLE_ofHalves]

/-! ## One bounded 8192-bit number (`Packed8192`) and the arithmetic form -/

/-- Block extraction by a constant right shift is division by a power of two. -/
theorem block_shiftRight_eq (v t : Nat) : Nat.shiftRight v (512 * t) = v / 2 ^ (512 * t) := by
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]

/-- The masked block (`PackedNat.slice`, shift then `land`) is `/` then `%`. -/
theorem block_slice_eq (v t : Nat) : PackedNat.slice v (512 * t) 512 = v / 2 ^ (512 * t) % 2 ^ 512 :=
  PackedNat.slice_eq v (512 * t) 512

/-- `step` reads only words `0 … 16` of its block. -/
theorem step_congr (a b d blk blk' : Nat) (h : ∀ i < 16, Swar.word blk i = Swar.word blk' i) :
    step a b d blk = step a b d blk' := by
  simp only [step]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide),
    h 15 (by decide)]

/-- `chunk16` reads only words `0 … 16` of each block. -/
theorem chunk16_congr (root : Bool) (chunk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Nat) (h0 : ∀ i < 16, Swar.word b0 i = Swar.word c0 i) (h1 : ∀ i < 16, Swar.word b1 i = Swar.word c1 i) (h2 : ∀ i < 16, Swar.word b2 i = Swar.word c2 i) (h3 : ∀ i < 16, Swar.word b3 i = Swar.word c3 i) (h4 : ∀ i < 16, Swar.word b4 i = Swar.word c4 i) (h5 : ∀ i < 16, Swar.word b5 i = Swar.word c5 i) (h6 : ∀ i < 16, Swar.word b6 i = Swar.word c6 i) (h7 : ∀ i < 16, Swar.word b7 i = Swar.word c7 i) (h8 : ∀ i < 16, Swar.word b8 i = Swar.word c8 i) (h9 : ∀ i < 16, Swar.word b9 i = Swar.word c9 i) (h10 : ∀ i < 16, Swar.word b10 i = Swar.word c10 i) (h11 : ∀ i < 16, Swar.word b11 i = Swar.word c11 i) (h12 : ∀ i < 16, Swar.word b12 i = Swar.word c12 i) (h13 : ∀ i < 16, Swar.word b13 i = Swar.word c13 i) (h14 : ∀ i < 16, Swar.word b14 i = Swar.word c14 i) (h15 : ∀ i < 16, Swar.word b15 i = Swar.word c15 i) :
    chunk16 root chunk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 = chunk16 root chunk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 := by
  simp only [chunk16]
  rw [step_congr _ _ _ _ _ h0, step_congr _ _ _ _ _ h1, step_congr _ _ _ _ _ h2, step_congr _ _ _ _ _ h3, step_congr _ _ _ _ _ h4, step_congr _ _ _ _ _ h5, step_congr _ _ _ _ _ h6, step_congr _ _ _ _ _ h7, step_congr _ _ _ _ _ h8, step_congr _ _ _ _ _ h9, step_congr _ _ _ _ _ h10, step_congr _ _ _ _ _ h11, step_congr _ _ _ _ _ h12, step_congr _ _ _ _ _ h13, step_congr _ _ _ _ _ h14, step_congr _ _ _ _ _ h15]

theorem word_div_mod (v k i : Nat) (hi : i < 16) :
    Swar.word (v / 2 ^ k % 2 ^ 512) i = Swar.word (Nat.shiftRight v k) i := by
  rw [Proofs.Crypto.Blake3.Swar.word_mod_two_pow (by omega), Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]

/-- **Arithmetic form.** `compress1024Div` (blocks by `/` and `%`) is `compress1024`. -/
theorem compress1024Div_eq (root : Bool) (chunk v : Nat) :
    compress1024Div root chunk v = compress1024 root chunk v := by
  unfold compress1024Div compress1024
  apply chunk16_congr
  · intro i hi; exact Proofs.Crypto.Blake3.Swar.word_mod_two_pow (by omega)
  · exact fun i hi => word_div_mod v 512 i hi
  · exact fun i hi => word_div_mod v 1024 i hi
  · exact fun i hi => word_div_mod v 1536 i hi
  · exact fun i hi => word_div_mod v 2048 i hi
  · exact fun i hi => word_div_mod v 2560 i hi
  · exact fun i hi => word_div_mod v 3072 i hi
  · exact fun i hi => word_div_mod v 3584 i hi
  · exact fun i hi => word_div_mod v 4096 i hi
  · exact fun i hi => word_div_mod v 4608 i hi
  · exact fun i hi => word_div_mod v 5120 i hi
  · exact fun i hi => word_div_mod v 5632 i hi
  · exact fun i hi => word_div_mod v 6144 i hi
  · exact fun i hi => word_div_mod v 6656 i hi
  · exact fun i hi => word_div_mod v 7168 i hi
  · exact fun i hi => word_div_mod v 7680 i hi

theorem compress1024Packed_eq (root : Bool) (chunk : Nat) (c : Packed8192) :
    compress1024Packed root chunk c = Swar.chunkOutputNat root chunk 1024 c.val :=
  compress1024_eq root chunk c.val

/-- **One `Packed8192`, bytes.** The specification on its 1024 little-endian bytes. -/
theorem compress1024Packed_spec (root : Bool) (chunk : Nat) (c : Packed8192) :
    compress1024Packed root chunk c = (CV.toO256 (chunkOutput compress32 root ⟨chunk, c.toListLE⟩)).toNat := by
  rw [compress1024Packed_eq, Swar.chunkOutputNat_unpack]; rfl

/-- One `Packed8192` and the two-sector page with the same value give the same output. -/
theorem compress1024Packed_toPacked (root : Bool) (chunk : Nat) (p : Blake3Page) :
    compress1024Packed root chunk p.toPacked = compress1024Page root chunk p := by
  rw [compress1024Page_eq, compress1024Packed, Blake3Page.val_toPacked]

/-! ### Split into two sectors, and concatenation -/

/-- The bytes of a one-number chunk are the low sector's 512 bytes, then the high sector's
(from the canonical `PackedNat.toListLE_join` and `Packed8192.ofSectors_toSectors`). -/
theorem toListLE_eq_toSectors (c : Packed8192) :
    c.toListLE = c.toSectors.1.toListLE ++ c.toSectors.2.toListLE := by
  conv_lhs => rw [← Packed8192.ofSectors_toSectors c]
  exact PackedNat.toListLE_join _ _ (by decide) (by decide)

/-- Concatenation: the chunk of two sectors as one number hashes like the two sectors. -/
theorem compress1024Packed_ofSectors (root : Bool) (chunk : Nat) (lo hi : Sector) :
    compress1024Packed root chunk (Packed8192.ofSectors lo hi) = compress1024Sectors root chunk lo hi := by
  rw [compress1024Sectors_eq, compress1024Packed, Packed8192.val_ofSectors]; rfl

/-- Split: hashing the two sectors of `c.toSectors` is hashing `c`. -/
theorem compress1024Split_eq (root : Bool) (chunk : Nat) (c : Packed8192) :
    compress1024Split root chunk c = compress1024Packed root chunk c := by
  rw [compress1024Split, ← compress1024Packed_ofSectors, Packed8192.ofSectors_toSectors]

/-- The split path meets the full-chunk spec on the sectors' bytes in stream order. -/
theorem compress1024Split_spec (root : Bool) (chunk : Nat) (c : Packed8192) :
    compress1024Split root chunk c =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, c.toSectors.1.toListLE ++ c.toSectors.2.toListLE⟩)).toNat := by
  rw [compress1024Split_eq, compress1024Packed_spec, toListLE_eq_toSectors]


/-- One `Packed8192` and sixteen cache lines with the same bytes give the same output. -/
theorem compress1024Packed_eq_lines (root : Bool) (chunk : Nat) (c : Packed8192) (ls : Vector CacheLine 16)
    (h : c.toListLE = linesBytes ls.toList) :
    compress1024Packed root chunk c = compress1024Lines root chunk ls := by
  rw [compress1024Packed_spec, compress1024Lines_spec, h]

/-- One `Packed8192` and 32 words with the same bytes give the same output. -/
theorem compress1024Packed_eq_words (root : Bool) (chunk : Nat) (c : Packed8192) (ws : Vector O256 32)
    (h : c.toListLE = wordsBytes ws.toList) :
    compress1024Packed root chunk c = compress1024Words root chunk ws := by
  rw [compress1024Packed_spec, compress1024Words_spec, h]

end Silmaril.Crypto.Blake3.Chunk1024
