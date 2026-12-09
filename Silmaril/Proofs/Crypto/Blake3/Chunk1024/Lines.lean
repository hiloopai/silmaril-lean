module

public import Silmaril.Proofs.Crypto.Blake3.Chunk1024.Entries
public import Silmaril.Prelude.CacheLine.Thms
import Mathlib.Tactic

/-! # The `CacheLine` entry points

Sixteen cache lines are the chunk with value `linesVal` (each line's 512-bit value, little-endian,
in stream order); `chunk16_eq` does the rest.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024

/-- Splitting a packed value at `32 m` bits: word `i` is word `i` of the low part below `m`, else
word `i - m` of the high part. -/
theorem word_mul_add_pow {x y m : Nat} (hy : y < 2 ^ (32 * m)) (i : Nat) :
    Swar.word (x * 2 ^ (32 * m) + y) i = if i < m then Swar.word y i else Swar.word x (i - m) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.mul_comm, Swar.testBit_word]
  split_ifs with hi
  · rw [Swar.testBit_word, Nat.testBit_two_pow_mul_add _ hy]
    by_cases hj : j < 32
    · simp [hj, show 32 * i + j < 32 * m by omega]
    · simp [hj]
  · rw [Swar.testBit_word, Nat.testBit_two_pow_mul_add _ hy]
    by_cases hj : j < 32
    · simp [hj, show ¬ 32 * i + j < 32 * m by omega, show 32 * i + j - 32 * m = 32 * (i - m) + j by omega]
    · simp [hj]

theorem word_linesVal : ∀ (l : List CacheLine) (j : Nat), j < 16 * l.length →
    Swar.word (linesVal l) j = Swar.word (l[j / 16]!).val (j % 16)
  | [], j, h => by simp at h
  | c :: l, j, h => by
    rw [show linesVal (c :: l) = linesVal l * 2 ^ (32 * 16) + c.val by
      simp only [linesVal, Nat.add_eq, Nat.mul_eq]; ring, word_mul_add_pow c.isLt]
    by_cases hj : j < 16
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, ite_false]
      rw [word_linesVal l (j - 16) (by simp at h; omega)]
      have e1 : (j - 16) / 16 + 1 = j / 16 := by omega
      have e2 : (j - 16) % 16 = j % 16 := by omega
      rw [e2, ← e1]
      simp

theorem leVal_linesBytes : ∀ l : List CacheLine, KBytes.leVal (linesBytes l) = linesVal l
  | [] => rfl
  | c :: l => by
    have ih := leVal_linesBytes l
    simp only [linesBytes, List.map_cons, List.flatten_cons] at *
    rw [KBytes.leVal_append, CacheLine.leVal_toListLE, CacheLine.length_toListLE, ih]
    simp only [linesVal, Nat.add_eq, Nat.mul_eq]
    norm_num

theorem length_linesBytes (l : List CacheLine) : (linesBytes l).length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [linesBytes, List.map_cons, List.flatten_cons, List.length_append,
      CacheLine.length_toListLE] at *
    rw [ih]; simp; ring

theorem lines16_eq (root : Bool) (chunk : Nat) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : CacheLine) :
    compress1024Lines16 root chunk l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 =
      Swar.chunkOutputNat root chunk 1024 (linesVal [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]) :=
  chunk16_eq root chunk _ (fun t => ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] : List CacheLine)[t]!.val) (fun t ht i hi => by
    rw [word_linesVal _ _ (by simp; omega), show (16 * t + i) / 16 = t by omega,
      show (16 * t + i) % 16 = i by omega])

theorem lines_eq_lines16 (root : Bool) (chunk : Nat) (ls : Vector CacheLine 16) :
    compress1024Lines root chunk ls = compress1024Lines16 root chunk ls[0] ls[1] ls[2] ls[3] ls[4] ls[5] ls[6] ls[7] ls[8] ls[9] ls[10] ls[11] ls[12] ls[13] ls[14] ls[15] := by
  simp only [compress1024Lines, compress1024Lines16, vector16_toList ls, peelLine]

end Silmaril.Proofs.Crypto.Blake3.Chunk1024
