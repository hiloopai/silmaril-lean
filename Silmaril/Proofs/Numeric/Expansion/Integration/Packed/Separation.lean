module

public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Bands
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! Nearest rounding preserves common binary lattices and separates the tail. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed EFT.Product

variable {f : Std.BinFormat} {t r : ℚ} {e : ℤ}

private theorem multiple_add (ht : Multiple e t) (hr : Multiple e r) : Multiple e (t + r) := by
  obtain ⟨m, rfl⟩ := ht
  obtain ⟨n, rfl⟩ := hr
  exact ⟨m + n, by simp [add_mul]⟩

private theorem multiple_sub (ht : Multiple e t) (hr : Multiple e r) : Multiple e (t - r) := by
  obtain ⟨m, rfl⟩ := ht
  obtain ⟨n, rfl⟩ := hr
  exact ⟨m - n, by simp [sub_mul]⟩

private theorem small_multiple (ht : Multiple e t) (hb : |t| < 2 ^ e) : t = 0 := by
  obtain ⟨m, rfl⟩ := ht
  have hp : 0 < (2 : ℚ) ^ e := by positivity
  rw [abs_mul, abs_of_pos hp] at hb
  have hm : |(m : ℚ)| < 1 := lt_of_mul_lt_mul_right (by simpa using hb) hp.le
  have hi : |m| < 1 := by exact_mod_cast hm
  rw [abs_lt] at hi
  simp [show m = 0 by omega]

/-- Compare with the adjacent coefficient on either side of a representation
of the rounded magnitude. The upper endpoint can carry into a new binade. -/
private theorem rounded_step (hr : EFT.Add.Rounded f t r) :
    ∃ d : ℤ, Multiple d r ∧ |t - r| < (2 : ℚ) ^ d := by
  obtain ⟨n, d, hn, hd, hv⟩ := hr.mag.rep
  have hp : 0 < (2 : ℚ) ^ d := by positivity
  refine ⟨d, ?_, ?_⟩
  · rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hv
      exact ⟨n, by simpa using hv⟩
    · rw [abs_of_nonpos h] at hv
      exact ⟨-(n : ℤ), by simp [← hv]⟩
  · rw [hr.dist, abs_lt]
    constructor
    · by_cases hz : n = 0
      · simp [hz] at hv
        rw [hv, abs_zero]
        linarith [abs_nonneg t]
      · have hm : f.grid.Rep (|r| - (2 : ℚ) ^ d) := by
          have ha := f.grid.rep_mul (K := ℚ) f.one_le_prec (show n - 1 ≤ 2 ^ f.grid.prec by omega) hd
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_mul, one_mul, ← hv] at ha
          exact ha
        have h := Precision.nearest_le hr.mag hm
        by_contra! he
        rw [abs_of_nonneg (show 0 ≤ |r| - 2 ^ d - |t| by linarith)] at h
        linarith [le_abs_self (|r| - |t|)]
    · have hm : f.grid.Rep (|r| + (2 : ℚ) ^ d) := by
        have ha := f.grid.rep_mul (K := ℚ) f.one_le_prec (show n + 1 ≤ 2 ^ f.grid.prec by omega) hd
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← hv] at ha
        exact ha
      have h := Precision.nearest_le hr.mag hm
      by_contra! he
      rw [abs_of_nonpos (show |r| + 2 ^ d - |t| ≤ 0 by linarith)] at h
      linarith [neg_le_abs (|r| - |t|)]

/-- On a finer output grid a nonzero error would be at least one step. -/
theorem rounded_multiple (hr : EFT.Add.Rounded f t r) (ht : Multiple e t) : Multiple e r := by
  obtain ⟨d, hd, hb⟩ := rounded_step hr
  rcases le_total e d with h | h
  · exact finer hd h
  · rw [← sub_eq_zero.mp (small_multiple (multiple_sub (finer ht h) hd) hb)]
    exact ht

variable {x y z : Binary64} {p : Pair Binary64}

private theorem inherits
    (h : ∀ k, Multiple k (val x) → Multiple k (val y) → Multiple k (val z)) :
    Inherits ops bands x y z := by
  change val z = 0 ∨ (val x ≠ 0 ∧ bands.low x ≤ bands.low z) ∨
    (val y ≠ 0 ∧ bands.low y ≤ bands.low z)
  by_contra! hn
  have key (a : Binary64) (ha : val a ≠ 0 → bands.low z < bands.low a) :
      Multiple (bands.low z + 1) (val a) := by
    by_cases hz : val a = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (multiple_iff hz).mpr (by have := ha hz; omega)
  have := (multiple_iff hn.1).mp (h _ (key x hn.2.1) (key y hn.2.2))
  omega

theorem tail_le_inputs (h : ops.twoSum x y = some p) :
    |val p.lo| ≤ |val x| ∧ |val p.lo| ≤ |val y| := by
  obtain ⟨hx, hy, _, _, hr, hl⟩ := sum_spec h
  rw [val_of_value hl]
  constructor
  · simpa using hr.nearest (EFT.Add.value_spec (value_finite hy)).1
  · simpa using hr.nearest (EFT.Add.value_spec (value_finite hx)).1

theorem sumSeparated : SumSeparated ops bands := by
  intro x y p h
  obtain ⟨_, _, r, hh, hr, hl⟩ := sum_spec h
  have hv : val p.hi = r := val_of_value hh
  have he : val p.lo = val x + val y - r := val_of_value hl
  refine ⟨inherits ?_, inherits ?_, ?_⟩
  · intro k hx hy
    rw [hv]
    exact rounded_multiple hr (multiple_add hx hy)
  · intro k hx hy
    rw [he]
    have ht := multiple_add hx hy
    exact multiple_sub ht (rounded_multiple hr ht)
  · intro hn
    change val p.lo ≠ 0 at hn
    have hp : val p.hi ≠ 0 := by
      intro hz
      have hb : |val p.lo| ≤ (2 : ℚ) ^ (-53 : ℤ) * (|val x + val y| + 0) := sumBound _ _ _ h
      rw [← hv, hz, sub_zero] at he
      rw [← he, add_zero] at hb
      have hu : (2 : ℚ) ^ (-53 : ℤ) < 1 := by norm_num
      exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hu (abs_pos.mpr hn))) hb
    refine ⟨hp, ?_, ?_⟩
    · obtain ⟨d, hd, hb⟩ := rounded_step hr
      rw [← hv] at hd
      rw [← he] at hb
      exact ((high_le_iff hn).mpr hb).trans ((multiple_iff hp).mp hd)
    · have hb := (tail_le_inputs h).2
      have hy : val y ≠ 0 := abs_pos.mp ((abs_pos.mpr hn).trans_le hb)
      exact (high_le_iff hn).mpr (hb.trans_lt ((high_le_iff hy).mp le_rfl))

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed
