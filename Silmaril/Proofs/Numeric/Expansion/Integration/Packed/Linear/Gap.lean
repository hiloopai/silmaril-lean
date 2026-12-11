module

public import Silmaril.Numeric.Expansion.Integration.Packed.Defs
import Silmaril.Numeric.Expansion.Integration.Packed.Thms
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! At a midpoint nearest-even leaves the low bit of the chosen coefficient clear. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed EFT.Product

variable {e : ℤ} {t r : ℚ} {f : Std.BinFormat}

private theorem signed_multiple {n : ℕ} (h : |r| = n * (2 : ℚ) ^ e) : Multiple e r := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr] at h
    exact ⟨n, by simpa using h⟩
  · rw [abs_of_nonpos hr] at h
    exact ⟨-(n : ℤ), by simp [← h]⟩

private theorem even_multiple {n : ℕ} (h : |r| = n * (2 : ℚ) ^ e) (he : n % 2 = 0) :
    Multiple (e + 1) r := by
  apply signed_multiple (n := n / 2)
  have hn : (n : ℚ) = (n / 2 : ℕ) * 2 := by exact_mod_cast (show n = n / 2 * 2 by omega)
  rw [h, hn, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
  ring

/-- Choose an output lattice with error *strictly* less than half a step. -/
theorem rounded_gap (hr : EFT.Add.Rounded f t r) :
    ∃ d : ℤ, Multiple d r ∧ |t - r| < (2 : ℚ) ^ (d - 1) := by
  let d := f.grid.qexp |t|
  let q := (2 : ℚ) ^ d
  let n := ⌊|t| / q⌋₊
  let m := ⌈|t| / q⌉₊
  have hp : 0 < q := by unfold q; positivity
  have hd : (n : ℚ) * q ≤ |t| := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hu : |t| ≤ (m : ℚ) * q := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hc : m ≤ n + 1 := Nat.ceil_le_floor_add_one _
  have hb : (m : ℚ) * q ≤ (n : ℚ) * q + q := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp.le
  have hv := hr.mag.unique (f.grid.roundMag_floor_ceil f.one_le_prec _ _ (abs_nonneg t))
  change |r| = Std.pick .nearestTiesToEven _ (n % 2 = 0) |t| (n * q) (m * q) at hv
  have hh : (2 : ℚ) ^ (d - 1) = q / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  rw [hr.dist]
  simp only [Std.pick, Std.pickBy] at hv
  split_ifs at hv with hl hg he
  · refine ⟨d, signed_multiple hv, ?_⟩
    rw [hv, hh, abs_of_nonneg (sub_nonneg.mpr hd)]
    linarith
  · refine ⟨d, signed_multiple hv, ?_⟩
    rw [hv, hh, abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  · refine ⟨d + 1, even_multiple hv he, ?_⟩
    rw [hv, add_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hd)]
    change _ < q
    linarith
  · by_cases heq : m = n
    · refine ⟨d, signed_multiple hv, ?_⟩
      rw [hv, hh, abs_of_nonpos (sub_nonpos.mpr hu)]
      rw [heq] at hu ⊢
      linarith
    · have hn : n ≤ m := Nat.floor_le_ceil _
      refine ⟨d + 1, even_multiple hv (by omega), ?_⟩
      rw [hv, add_sub_cancel_right, abs_of_nonpos (sub_nonpos.mpr hu)]
      change _ < q
      linarith

/-- The open endpoint of the low band leaves a vacant bit below the high word. -/
theorem gap {hi lo : Binary64} (hr : EFT.Add.Rounded f t (val hi)) (he : val lo = t - val hi)
    (hh : val hi ≠ 0) (hl : val lo ≠ 0) : bands.high lo < bands.low hi := by
  obtain ⟨d, hm, hb⟩ := rounded_gap hr
  rw [← he] at hb
  have h₁ := (high_le_iff hl).mpr hb
  have h₂ := (multiple_iff hh).mp hm
  omega

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear
