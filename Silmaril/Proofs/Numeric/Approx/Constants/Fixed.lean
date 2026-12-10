module

public import Silmaril.Numeric.Approx.Constants.Defs
import Silmaril.Numeric.FixedPoint.Thms
import Silmaril.Numeric.Approx.Core.Thms

/-! # Nearest-even on a bounded fixed-point grid -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.FixedPoint Silmaril.Numeric.Ieee754.FlagSpec

private theorem half (t : ℝ) : |(roundInt .nearestTiesToEven t : ℝ) - t| ≤ 1 / 2 := by
  have h := Int.floor_add_fract t
  have hl := Int.fract_nonneg t
  have hu := Int.fract_lt_one t
  simp only [roundInt]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem value (F : Format) (a : Number F) :
    a.toReal = (a.raw : ℝ) * (F.step : ℝ) := by simp [Number.toReal, Number.toRat]

private theorem gap {F : Format} (a b : Number F) (h : b.toRat ≠ a.toRat) :
    (F.step : ℝ) ≤ |b.toReal - a.toReal| := by
  have hn : b.raw ≠ a.raw := fun he => h (by simp [Number.toRat, he])
  have hd : (1 : ℤ) ≤ |b.raw - a.raw| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hn)
    omega
  have hd' : (1 : ℝ) ≤ |(b.raw : ℝ) - a.raw| := by exact_mod_cast hd
  have hs : (0 : ℝ) ≤ F.step := Rat.cast_nonneg.mpr F.step_pos.le
  rw [value, value, ← sub_mul, abs_mul, abs_of_nonneg hs]
  simpa using mul_le_mul_of_nonneg_right hd' hs

theorem fixed_spec {i : Interval} {x : ℝ} (hx : i.Contains x) {F : Format} {a : Number F}
    (ha : i.fixed? F = some a) : FixedCorrect x a := by
  simp only [Interval.fixed?] at ha
  split at ha
  · rename_i agree
    have hl := (Number.ofRaw?_eq_some_iff _ _).mp ha
    have hu := agree.2.symm.trans hl
    have cast (t : ℚ) : roundInt .nearestTiesToEven ((t : ℝ) / F.step) =
        F.roundedRaw .nearestTiesToEven t := by
      rw [← Rat.cast_div, roundInt_ratCast]
      rfl
    have hs : (0 : ℝ) < F.step := Rat.cast_pos.mpr F.step_pos
    have l := div_lt_div_of_pos_right hx.1 hs
    have u := div_lt_div_of_pos_right hx.2 hs
    have err : |a.toReal - x| < (F.step : ℝ) / 2 := by
      have lerr := (abs_le.mp (half ((i.lo : ℝ) / F.step))).2
      have uerr := (abs_le.mp (half ((i.hi : ℝ) / F.step))).1
      rw [cast, hl] at lerr
      rw [cast, hu] at uerr
      have h : |(a.raw : ℝ) - x / F.step| < 1 / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have hh := mul_lt_mul_of_pos_right h hs
      rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul, div_mul_cancel₀ _ hs.ne'] at hh
      rw [value]
      linarith
    refine ⟨?_, err, ?_⟩
    · have lower := roundInt_mono .nearestTiesToEven l.le
      have upper := roundInt_mono .nearestTiesToEven u.le
      rw [cast, hl] at lower
      rw [cast, hu] at upper
      exact le_antisymm lower upper
    · refine ⟨rfl, ?_⟩
      rintro y ⟨b, hb⟩ hy
      have hv : b.toReal = y := Silmaril.Numeric.Approx.Value.finite_inj.mp hb
      subst y
      have hne : b.toRat ≠ a.toRat := fun he => hy (by simp [Number.toReal, he])
      change |a.toReal - x| < |b.toReal - x|
      have tri := abs_sub_le b.toReal x a.toReal
      rw [abs_sub_comm x] at tri
      linarith [gap a b hne]
  · contradiction

end Silmaril.Proofs.Numeric.Approx.Constants
