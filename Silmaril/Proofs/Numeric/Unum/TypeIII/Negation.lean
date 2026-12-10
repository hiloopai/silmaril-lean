module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Branch
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Reflection
import Silmaril.Proofs.Numeric.Unum.TypeIII.Rounding

/-! Reflection reverses the two candidate words and exchanges their tie parities. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII Posit

variable {n i j : Nat}

theorem neg_zero (h : 2 ≤ n) : -zero h = zero h := by
  apply bits_inj
  change -(0 : BitVec n) = 0
  simp

theorem neg_nar (h : 2 ≤ n) : -nar h = nar h := by
  apply bits_inj
  apply BitVec.toNat_inj.mp
  change (-(nar h).bits).toNat = _
  rw [BitVec.toNat_neg, nar_bits, radix h]
  have := Nat.two_pow_pos (n - 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem neg_word (h : 2 ≤ n) (s : Bool) (hi : 0 < i) (hj : 0 < j)
    (hsum : i + j = 2 ^ (n - 1)) : -word h s i = word h (!s) j := by
  apply bits_inj
  apply BitVec.toNat_inj.mp
  change (-(word h s i).bits).toNat = _
  rw [BitVec.toNat_neg, word_bits h s (by unfold lastPayload; omega),
    word_bits h (!s) (by unfold lastPayload; omega), radix h]
  cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem toRat?_neg (p : Posit n) : (-p).toRat? = p.toRat?.map Neg.neg := by
  have h := p.valid
  by_cases hz : p.payload = 0
  · have he := word_of_payload p
    rw [hz] at he
    cases hs : p.signBit
    · have : p = zero h := by simpa [word, hs, zero] using he.symm
      simp [this, neg_zero, toRat?_zero]
    · have : p = nar h := by simpa [word, hs, nar] using he.symm
      rw [this, neg_nar]
      simp [toRat?, (decode_none (nar h)).2 rfl]
  · let j := 2 ^ (n - 1) - p.payload
    have hi := payload_lt p
    have hj : 0 < j := by omega
    have he : p.payload + j = 2 ^ (n - 1) := by omega
    rw [← word_of_payload p, neg_word h _ (by omega) hj he,
      toRat?_word h _ hj (by unfold lastPayload; omega),
      toRat?_word h _ (by omega) (by unfold lastPayload; omega),
      valueAt_reflect h _ (by omega) hj he]
    rfl

private theorem select_reflect (h : 2 ≤ n) (s : Bool) (x : ℚ)
    (hsum : i + j + 1 = 2 ^ (n - 1)) :
    select n s x i + select n (!s) (-x) j = 2 ^ (n - 1) := by
  have ht : threshold n (!s) j = -threshold n s i := by
    apply valueAt_reflect (by omega) s (by omega) (by omega)
    rw [Nat.add_sub_cancel, radix h]
    omega
  have even : 2 ^ (n - 1) % 2 = 0 := by rw [show n - 1 = n - 2 + 1 by omega, pow_succ]; omega
  simp only [select, ht, neg_lt_neg_iff, neg_inj]
  rcases lt_trichotomy x (threshold n s i) with hl | he | hr
  · simp [hl, hl.not_gt, hl.ne]; omega
  · simp only [he, lt_self_iff_false, true_and, false_or]
    split <;> split <;> omega
  · simp [hr, hr.not_gt, hr.ne']; omega

private theorem index_reflect (h : 2 ≤ n) (s : Bool) (x : ℚ) :
    roundIndex n s x + roundIndex n (!s) (-x) = 2 ^ (n - 1) := by
  have hp := last_pos h
  have hs : 1 + lastPayload n = 2 ^ (n - 1) := by unfold lastPayload at *; omega
  by_cases hl : x ≤ valueAt n s 1
  · have hr : valueAt n (!s) (lastPayload n) ≤ -x := by
      rw [valueAt_reflect h s (by omega) hp hs]; exact neg_le_neg hl
    rw [roundIndex_first h hl, roundIndex_last h hr, hs]
  by_cases hr : valueAt n s (lastPayload n) ≤ x
  · have hl' : -x ≤ valueAt n (!s) 1 := by
      rw [valueAt_reflect h s hp (by omega) (by omega)]; exact neg_le_neg hr
    rw [roundIndex_last h hr, roundIndex_first h hl']; omega
  let k := Silmaril.Numeric.Ieee754.Bisection.lastLE (valueAt n s) x 1 (lastPayload n)
  let l := lastPayload n - k
  obtain ⟨hk, hj, h₁, h₂⟩ := bracket h (le_of_not_ge hl) (lt_of_not_ge hr)
  have hlow : valueAt n (!s) l = -valueAt n s (k + 1) :=
    valueAt_reflect h s (by omega) (by omega) (by omega)
  have hhigh : valueAt n (!s) (l + 1) = -valueAt n s k :=
    valueAt_reflect h s hk (by omega) (by omega)
  rcases h₁.lt_or_eq with lt | eq
  · rw [roundIndex_between h hk hj lt.le h₂,
      roundIndex_between h (i := l) (by omega) (by omega)
        (by rw [hlow]; exact neg_le_neg h₂.le) (by rw [hhigh]; exact neg_lt_neg lt)]
    exact select_reflect h s x (by omega)
  · change valueAt n s k = x at eq
    rw [← eq, ← hhigh, roundIndex_at h s hk hj.le, roundIndex_at h (!s) (by omega) (by omega)]
    omega

theorem roundRat_neg (h : 2 ≤ n) (x : ℚ) : roundRat h (-x) = -roundRat h x := by
  by_cases hz : x = 0
  · simp [hz, roundRat, neg_zero]
  have hs : decide (-x < 0) = !decide (x < 0) := by
    rcases lt_or_gt_of_ne hz with hl | hr
    · simp [hl, hl.not_gt]
    · simp [hr, hr.not_gt]
  simp only [roundRat, hz, neg_eq_zero, ↓reduceIte, hs]
  exact (neg_word h _ (roundIndex_bounds h _ x).1 (roundIndex_bounds h _ (-x)).1
    (index_reflect h _ x)).symm

end Silmaril.Proofs.Numeric.Unum.TypeIII
