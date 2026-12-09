module

public import Silmaril.Proofs.Crypto.Blake3.Chunk1024.Compress
public import Silmaril.Prelude.Sector.Page.Thms
import Mathlib.Tactic

/-! # Typed entry points: sectors and `O256` words

Each entry point is `chunk16` with its own blocks; `chunk16_eq` reduces it to #6961's
`chunkOutputNat` on the stream value of the chunk:
* two sectors: `s0.val + 2 ^ 4096 * s1.val` (`Blake3Page.toNat`);
* 32 words: `wordsVal`, the words little-endian in stream order.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024
open Silmaril.Proofs.Crypto.Blake3.Wide

/-! ## Sectors -/

theorem word_low {s0 s1 j : Nat} (h0 : s0 < 2 ^ 4096) (hj : j < 128) :
    Swar.word (s0 + 2 ^ 4096 * s1) j = Swar.word s0 j := by
  rw [← Swar.word_mod_two_pow (n := 4096) (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

theorem word_high {s0 s1 : Nat} (h0 : s0 < 2 ^ 4096) (j : Nat) :
    Swar.word (s0 + 2 ^ 4096 * s1) (128 + j) = Swar.word s1 j := by
  have := word_shift (s0 + 2 ^ 4096 * s1) 8 j
  rw [show 16 * 8 + j = 128 + j by ring] at this
  rw [← this]
  congr 1
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, show 512 * 8 = 4096 by rfl,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add]

/-- The blocks of `compress1024Sectors`. -/
def sectorBlocks (s0 s1 : Sector) : List Nat := [s0.val, Nat.shiftRight s0.val 512, Nat.shiftRight s0.val 1024, Nat.shiftRight s0.val 1536, Nat.shiftRight s0.val 2048, Nat.shiftRight s0.val 2560, Nat.shiftRight s0.val 3072, Nat.shiftRight s0.val 3584, s1.val, Nat.shiftRight s1.val 512, Nat.shiftRight s1.val 1024, Nat.shiftRight s1.val 1536, Nat.shiftRight s1.val 2048, Nat.shiftRight s1.val 2560, Nat.shiftRight s1.val 3072, Nat.shiftRight s1.val 3584]

theorem sectorBlocks_word (s0 s1 : Sector) (t i : Nat) (ht : t < 16) (hi : i < 16) :
    Swar.word (sectorBlocks s0 s1)[t]! i = Swar.word (s0.val + 2 ^ 4096 * s1.val) (16 * t + i) := by
  have lo : ∀ u < 8, Swar.word (Nat.shiftRight s0.val (512 * u)) i =
      Swar.word (s0.val + 2 ^ 4096 * s1.val) (16 * u + i) := fun u hu => by
    rw [word_shift, word_low s0.isLt (by omega)]
  have hi' : ∀ u < 8, Swar.word (Nat.shiftRight s1.val (512 * u)) i =
      Swar.word (s0.val + 2 ^ 4096 * s1.val) (16 * (u + 8) + i) := fun u hu => by
    rw [word_shift, show 16 * (u + 8) + i = 128 + (16 * u + i) by ring, word_high s0.isLt]
  interval_cases t
  · exact lo 0 (by decide)
  · exact lo 1 (by decide)
  · exact lo 2 (by decide)
  · exact lo 3 (by decide)
  · exact lo 4 (by decide)
  · exact lo 5 (by decide)
  · exact lo 6 (by decide)
  · exact lo 7 (by decide)
  · exact hi' 0 (by decide)
  · exact hi' 1 (by decide)
  · exact hi' 2 (by decide)
  · exact hi' 3 (by decide)
  · exact hi' 4 (by decide)
  · exact hi' 5 (by decide)
  · exact hi' 6 (by decide)
  · exact hi' 7 (by decide)

theorem sectors_eq (root : Bool) (chunk : Nat) (s0 s1 : Sector) :
    compress1024Sectors root chunk s0 s1 = Swar.chunkOutputNat root chunk 1024 (s0.val + 2 ^ 4096 * s1.val) :=
  chunk16_eq root chunk _ (fun t => (sectorBlocks s0 s1)[t]!) (fun t ht i hi => sectorBlocks_word s0 s1 t i ht hi)

/-! ## Words -/

theorem word_pair (a b : O256) (i : Nat) :
    Swar.word (pair a b) i = if i < 8 then Swar.word a.toNat i else Swar.word b.toNat (i - 8) := by
  have e : pair a b = b.toNat * 2 ^ 256 + a.toNat := by
    show a.toNat + b.toNat <<< 256 = _
    rw [Nat.shiftLeft_eq, Nat.add_comm]
  rw [e]
  exact Swar.word_mul_add a.isLt i

theorem word_wordsVal : ∀ (l : List O256) (j : Nat), j < 8 * l.length →
    Swar.word (wordsVal l) j = Swar.word (l[j / 8]!).toNat (j % 8)
  | [], j, h => by simp at h
  | w :: l, j, h => by
    rw [show wordsVal (w :: l) = wordsVal l * 2 ^ 256 + w.toNat by
      simp only [wordsVal, Nat.add_eq, Nat.mul_eq]; ring, Swar.word_mul_add w.isLt]
    by_cases hj : j < 8
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, ite_false]
      rw [word_wordsVal l (j - 8) (by simp at h; omega)]
      have e1 : (j - 8) / 8 + 1 = j / 8 := by omega
      have e2 : (j - 8) % 8 = j % 8 := by omega
      rw [e2, ← e1]
      simp

theorem toNat_lt_256 (w : O256) : w.toNat < 256 ^ 32 := by
  have := w.isLt; simpa using this

theorem leVal_wordsBytes : ∀ l : List O256, KBytes.leVal (wordsBytes l) = wordsVal l
  | [] => rfl
  | w :: l => by
    have ih := leVal_wordsBytes l
    simp only [wordsBytes, List.map_cons, List.flatten_cons] at *
    rw [KBytes.leVal_append, KBytes.leVal_unpack, KBytes.length_unpack, Nat.mod_eq_of_lt (toNat_lt_256 w), ih]
    simp only [wordsVal, Nat.add_eq, Nat.mul_eq]
    norm_num

theorem length_wordsBytes (l : List O256) : (wordsBytes l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [wordsBytes, List.map_cons, List.flatten_cons, List.length_append, KBytes.length_unpack] at *
    rw [ih]; simp; ring

theorem words32_eq (root : Bool) (chunk : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 : O256) :
    compress1024Words32 root chunk w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 =
      Swar.chunkOutputNat root chunk 1024 (wordsVal [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31]) := by
  apply chunk16_eq root chunk _ (fun t => pair ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31] : List O256)[2 * t]! ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31] : List O256)[2 * t + 1]!)
  intro t ht i hi
  rw [word_pair, word_wordsVal _ _ (by simp; omega)]
  by_cases h8 : i < 8
  · simp only [h8, ite_true, show (16 * t + i) / 8 = 2 * t by omega, show (16 * t + i) % 8 = i by omega]
  · simp only [h8, ite_false, show (16 * t + i) / 8 = 2 * t + 1 by omega,
      show (16 * t + i) % 8 = i - 8 by omega]

/-! ## Containers -/

theorem vector32_toList {α : Type} (ws : Vector α 32) : ws.toList = [ws[0], ws[1], ws[2], ws[3], ws[4], ws[5], ws[6], ws[7], ws[8], ws[9], ws[10], ws[11], ws[12], ws[13], ws[14], ws[15], ws[16], ws[17], ws[18], ws[19], ws[20], ws[21], ws[22], ws[23], ws[24], ws[25], ws[26], ws[27], ws[28], ws[29], ws[30], ws[31]] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.length_toList] at h1
  rw [Vector.getElem_toList]
  interval_cases i <;> simp

theorem vector16_toList {α : Type} (bs : Vector α 16) : bs.toList = [bs[0], bs[1], bs[2], bs[3], bs[4], bs[5], bs[6], bs[7], bs[8], bs[9], bs[10], bs[11], bs[12], bs[13], bs[14], bs[15]] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.length_toList] at h1
  rw [Vector.getElem_toList]
  interval_cases i <;> simp

theorem words_eq_words32 (root : Bool) (chunk : Nat) (ws : Vector O256 32) :
    compress1024Words root chunk ws = compress1024Words32 root chunk ws[0] ws[1] ws[2] ws[3] ws[4] ws[5] ws[6] ws[7] ws[8] ws[9] ws[10] ws[11] ws[12] ws[13] ws[14] ws[15] ws[16] ws[17] ws[18] ws[19] ws[20] ws[21] ws[22] ws[23] ws[24] ws[25] ws[26] ws[27] ws[28] ws[29] ws[30] ws[31] := by
  simp only [compress1024Words, compress1024Words32, vector32_toList ws, peel2]

theorem blocks_eq_words32 (root : Bool) (chunk : Nat) (bs : Vector (O256 × O256) 16) :
    compress1024Blocks root chunk bs = compress1024Words32 root chunk bs[0].1 bs[0].2 bs[1].1 bs[1].2 bs[2].1 bs[2].2 bs[3].1 bs[3].2 bs[4].1 bs[4].2 bs[5].1 bs[5].2 bs[6].1 bs[6].2 bs[7].1 bs[7].2 bs[8].1 bs[8].2 bs[9].1 bs[9].2 bs[10].1 bs[10].2 bs[11].1 bs[11].2 bs[12].1 bs[12].2 bs[13].1 bs[13].2 bs[14].1 bs[14].2 bs[15].1 bs[15].2 := by
  simp only [compress1024Blocks, compress1024Words32, vector16_toList bs, peel1]

theorem tree_eq_words32 (root : Bool) (chunk : Nat) (t : WordTree) :
    compress1024Tree root chunk t = compress1024Words32 root chunk t.1.1.1.1.1 t.1.1.1.1.2 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2.1.1 t.1.1.2.1.2 t.1.1.2.2.1 t.1.1.2.2.2 t.1.2.1.1.1 t.1.2.1.1.2 t.1.2.1.2.1 t.1.2.1.2.2 t.1.2.2.1.1 t.1.2.2.1.2 t.1.2.2.2.1 t.1.2.2.2.2 t.2.1.1.1.1 t.2.1.1.1.2 t.2.1.1.2.1 t.2.1.1.2.2 t.2.1.2.1.1 t.2.1.2.1.2 t.2.1.2.2.1 t.2.1.2.2.2 t.2.2.1.1.1 t.2.2.1.1.2 t.2.2.1.2.1 t.2.2.1.2.2 t.2.2.2.1.1 t.2.2.2.1.2 t.2.2.2.2.1 t.2.2.2.2.2 := rfl

theorem blocks_words (bs : Vector (O256 × O256) 16) :
    ([bs[0].1, bs[0].2, bs[1].1, bs[1].2, bs[2].1, bs[2].2, bs[3].1, bs[3].2, bs[4].1, bs[4].2, bs[5].1, bs[5].2, bs[6].1, bs[6].2, bs[7].1, bs[7].2, bs[8].1, bs[8].2, bs[9].1, bs[9].2, bs[10].1, bs[10].2, bs[11].1, bs[11].2, bs[12].1, bs[12].2, bs[13].1, bs[13].2, bs[14].1, bs[14].2, bs[15].1, bs[15].2] : List O256) = bs.toList.flatMap (fun p => [p.1, p.2]) := by
  rw [vector16_toList bs]; rfl

end Silmaril.Proofs.Crypto.Blake3.Chunk1024
