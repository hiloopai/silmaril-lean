module

public import Silmaril.Numeric.Exact.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

public section

namespace Silmaril.Proofs.Numeric.Exact

open Silmaril.Numeric.Exact

/-- Every prime multiplicity in a positive denominator is at most its binary logarithm. -/
private theorem dvd_pow_log2 {d b : Nat} (hd : d ≠ 0) (hb : b ≠ 0)
    (h : ∃ n : Nat, d ∣ b ^ n) : d ∣ b ^ d.log2 := by
  obtain ⟨n, hn⟩ := h
  apply (Nat.factorization_prime_le_iff_dvd hd (pow_ne_zero _ hb)).mp
  intro p hp
  have hle := (Nat.factorization_prime_le_iff_dvd hd (pow_ne_zero n hb)).mpr hn p hp
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle ⊢
  by_cases hz : b.factorization p = 0
  · simpa [hz] using hle
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hd))

theorem decimal_roundTrip (x : Decimal) : Decimal.ofRat? x.toRat = some x := by
  have h := dvd_pow_log2 x.toRat.den_nz (by decide : 10 ≠ 0) x.property
  rw [Decimal.ofRat?, dite_eq_left h]
  rfl

theorem dyadic_roundTrip (x : Dyadic) : Dyadic.ofRat? x.toRat = some x := by
  have h : x.precision ≤ some (x.toRat.den.log2 : Int) := by
    rcases x with _ | ⟨m, n | n, hm⟩
    · simp
    · simp [Dyadic.precision, Dyadic.toRat, Nat.log2_eq_log_two, Nat.log_pow]
    · simp [Dyadic.precision]; omega
  simp [Dyadic.ofRat?, Dyadic.roundDown_eq_self_of_le h]

theorem decimal_exists_ofScaled (x : Decimal) :
    ∃ (m : Int) (n : Nat), x = Decimal.ofScaled m (-(n : Int)) := by
  obtain ⟨n, k, hk⟩ := x.property
  refine ⟨x.toRat.num * k, n, Subtype.ext ?_⟩
  change x.toRat = (↑(x.toRat.num * k) : ℚ) * (10 : ℚ) ^ (-(n : Int))
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ (by decide))]
  have h : (10 : ℚ) ^ n = (x.toRat.den : ℚ) * k := by exact_mod_cast hk
  rw [h, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem scaled_binary_decimal (m : Int) (n : Nat) :
    (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) =
      (↑(m * 5 ^ n) : ℚ) * (10 : ℚ) ^ (-(n : Int)) := by
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, zpow_neg, zpow_natCast,
    ← inv_pow, mul_assoc, ← mul_pow]
  rw [show (5 : ℚ) * 10⁻¹ = 2⁻¹ by decide +kernel]

end Silmaril.Proofs.Numeric.Exact
