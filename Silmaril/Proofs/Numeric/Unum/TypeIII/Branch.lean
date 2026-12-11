module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Range
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value
import Silmaril.Proofs.Numeric.Unum.TypeIII.Widen

/-! Ordered nonzero payloads and the wider word used by §4.1. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII Posit

variable {n i j : Nat}

theorem last_pos (h : 2 ≤ n) : 1 ≤ lastPayload n := by
  unfold lastPayload
  rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
  have := Nat.two_pow_pos (n - 2)
  omega

theorem last_succ (h : 2 ≤ n) : lastPayload (n + 1) = 2 * lastPayload n + 1 := by
  simp only [lastPayload, Nat.add_sub_cancel, radix h]
  have := Nat.two_pow_pos (n - 1)
  omega

theorem word_bits (h : 2 ≤ n) (s : Bool) (hi : i ≤ lastPayload n) :
    (word h s i).bits.toNat = (if s then 2 ^ (n - 1) else 0) + i := by
  apply Nat.mod_eq_of_lt
  rw [radix h]
  have := Nat.two_pow_pos (n - 1)
  unfold lastPayload at hi
  split <;> omega

theorem word_fields (h : 2 ≤ n) (s : Bool) (hi : i ≤ lastPayload n) :
    (word h s i).signBit = s ∧ (word h s i).payload = i := by
  have hp := Nat.two_pow_pos (n - 1)
  have hu : i < 2 ^ (n - 1) := by unfold lastPayload at hi; omega
  cases s <;> simp [payload, signBit, word_bits h _ hi, hu.not_ge]

theorem word_of_payload (p : Posit n) : word p.valid p.signBit p.payload = p := by
  apply bits_inj
  apply BitVec.toNat_inj.mp
  rw [word_bits _ _ (by have := payload_lt p; unfold lastPayload; omega)]
  simp only [payload, signBit, decide_eq_true_eq]
  split <;> omega

theorem toRat?_word (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i ≤ lastPayload n) :
    (word h s i).toRat? = some (valueAt n s i) := by
  obtain ⟨hs, hp⟩ := word_fields h s hj
  simp [toRat?, decode, fields, hs, hp, valueAt, show i ≠ 0 by omega]

theorem toRat?_zero (h : 2 ≤ n) : (zero h).toRat? = some 0 := by
  simp [toRat?, decode, payload, signBit, zero]

theorem valueAt_lt (h : 2 ≤ n) (s : Bool) (hij : i < j) (hj : j ≤ lastPayload n) :
    valueAt n s i < valueAt n s j := by
  apply value_order s _ _ _ hij
  rw [show n - 2 + 1 = n - 1 by omega]
  unfold lastPayload at hj
  omega

theorem valueAt_le (h : 2 ≤ n) (s : Bool) (hij : i ≤ j) (hj : j ≤ lastPayload n) :
    valueAt n s i ≤ valueAt n s j := by
  rcases hij.lt_or_eq with hlt | rfl
  · exact (valueAt_lt h s hlt hj).le
  · exact le_rfl

theorem valueAt_first (h : 2 ≤ n) (s : Bool) :
    valueAt n s 1 =
      if s then -(2 : ℚ) ^ (4 * ((n : Int) - 2)) else (2 : ℚ) ^ (-(4 * ((n : Int) - 2))) := by
  rw [valueAt, read_first, value_empty, Int.ofNat_sub h, mul_neg, neg_neg]
  rfl

theorem valueAt_last (h : 2 ≤ n) (s : Bool) :
    valueAt n s (lastPayload n) =
      if s then -(2 : ℚ) ^ (-(4 * ((n : Int) - 2))) else (2 : ℚ) ^ (4 * ((n : Int) - 2)) := by
  rw [valueAt, lastPayload, show n - 1 = n - 2 + 1 by omega, read_last, value_empty, Int.ofNat_sub h]
  rfl

private theorem valueAt_widen (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i ≤ lastPayload n) :
    valueAt (n + 1) s (2 * i) = valueAt n s i := by
  unfold valueAt
  rw [show n + 1 - 2 = (n - 2) + 1 by omega, mul_comm 2 i, read_step]
  · rw [show n - 2 + 1 = n - 1 by omega]; unfold lastPayload at hj; omega
  · omega

theorem threshold_between (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i < lastPayload n) :
    valueAt n s i < threshold n s i ∧ threshold n s i < valueAt n s (i + 1) := by
  rw [threshold, ← valueAt_widen h s hi hj.le, ← valueAt_widen h s (by omega) hj]
  have := last_succ h
  constructor <;> apply valueAt_lt (by omega) <;> omega

theorem threshold_bits (h : 2 ≤ n) (s : Bool) (hi : i < lastPayload n) :
    (word (show 2 ≤ n + 1 by omega) s (2 * i + 1)).bits.toNat =
      2 * (word h s i).bits.toNat + 1 ∧ (word h s i).bits.toNat % 2 = i % 2 := by
  have := last_succ h
  rw [word_bits _ _ (by omega), word_bits h s hi.le, Nat.add_sub_cancel, radix h,
    show n - 1 = n - 2 + 1 by omega, pow_succ]
  split <;> omega

end Silmaril.Proofs.Numeric.Unum.TypeIII
