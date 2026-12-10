module

public import Silmaril.Numeric.Approx.Formats.Defs

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats

open Silmaril.Numeric.Approx.Formats

variable {f : Floating} {q : ℚ}

theorem quantum_pos (f : Floating) (e : ℤ) : 0 < f.quantum e := by
  have := f.radix_ge
  unfold Floating.quantum
  positivity

theorem magnitude_le (h : f.Contains q) : |q| ≤ f.maxFinite := by
  obtain ⟨n, e, hn, -, he, hq⟩ := h
  rw [hq]
  have hb : (1 : ℚ) ≤ f.radix := Nat.one_le_cast.mpr (le_trans (by decide) f.radix_ge)
  exact mul_le_mul (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hn))
    (zpow_le_zpow_right₀ hb he) (quantum_pos _ _).le (Nat.cast_nonneg _)

theorem multiple (h : f.Contains q) : ∃ k : ℤ, q = k * f.quantum f.qmin := by
  obtain ⟨n, e, -, he, -, hq⟩ := h
  let a := n * f.radix ^ (e - f.qmin).toNat
  have hb : (f.radix : ℚ) ≠ 0 := by have := f.radix_ge; positivity
  have ha : |q| = (a : ℚ) * f.quantum f.qmin := by
    rw [hq]
    simp only [a, Nat.cast_mul, Nat.cast_pow, Floating.quantum, mul_assoc, ← zpow_natCast,
      ← zpow_add₀ hb, Int.toNat_of_nonneg (sub_nonneg.mpr he), sub_add_cancel]
  rcases le_total 0 q with hp | hn
  · exact ⟨a, by simpa [abs_of_nonneg hp] using ha⟩
  · exact ⟨-(a : ℤ), by simpa [abs_of_nonpos hn] using congrArg Neg.neg ha⟩

theorem digitsAt_full (f : Floating) (e : ℤ) :
    f.digitsAt e = f.precision ↔ f.emin ≤ e ∧ e ≤ f.emax := by
  have := f.precision_pos
  unfold Floating.digitsAt Floating.qmin
  split <;> omega

/-- A value below the next radix power cannot fill more digit positions
than the available capacity, even using the smallest quantum. -/
theorem significand_lt {n : ℕ} {e k : ℤ} (hn : n < f.limit) (hk : f.qmin ≤ k)
    (he : f.qmin ≤ e) (he' : e ≤ f.emax) (hx : (n : ℚ) * f.quantum k < f.quantum (e + 1)) :
    n < f.radix ^ f.digitsAt e := by
  by_cases h : f.emin ≤ e
  · rw [(digitsAt_full f e).mpr ⟨h, he'⟩]
    exact hn
  have hd : (f.digitsAt e : ℤ) + f.qmin = e + 1 := by
    unfold Floating.digitsAt Floating.qmin at *
    split <;> omega
  have hb : (1 : ℚ) ≤ f.radix := Nat.one_le_cast.mpr (le_trans (by decide) f.radix_ge)
  have hj : f.quantum f.qmin ≤ f.quantum k := zpow_le_zpow_right₀ hb hk
  have hy : f.quantum (e + 1) = (f.radix ^ f.digitsAt e : ℕ) * f.quantum f.qmin := by
    rw [← hd, Floating.quantum, zpow_add₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hb)),
      zpow_natCast, Nat.cast_pow]
    rfl
  rw [hy] at hx
  have := (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n)).trans_lt hx
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right this (quantum_pos _ _).le)

end Silmaril.Proofs.Numeric.Approx.Formats
