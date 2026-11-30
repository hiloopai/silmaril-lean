module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Series.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Thms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! The coefficient recurrence gives the equations and determines their solution by degree. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.SeriesProofs

open PowerSeries

private theorem coeff_square (f : Nat → Nat) (n : Nat) :
    coeff n (mk (fun k => (f k : ℚ)) ^ 2) =
      (((List.finRange (n + 1)).map fun k => f k.val * f (n - k.val)).sum : ℚ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range, Fin.sum_univ_def, Nat.cast_list_sum, List.map_map]
  simp only [coeff_mk, ← Nat.cast_mul]
  rfl

theorem series_eq (m : Nat) :
    series m = X ^ 2 * (variableSeries m + series (m + 1) + series m ^ 2) := by
  ext n
  rcases n with _ | _ | n
  · simp [series, coeff_X_pow_mul']
  · simp [series, coeff_X_pow_mul']
  · change coeff (n + 2) (series m) = coeff (n + 2) _
    rw [coeff_X_pow_mul]
    simp only [map_add, series, variableSeries, coeff_mk, coeff_square, count_succ_succ,
      Nat.cast_add]
    by_cases h : n < m <;> simp [h]

theorem seriesAll_eq :
    seriesAll = X ^ 2 * (variableSeriesAll + seriesAll + seriesAll ^ 2) := by
  ext n
  rcases n with _ | _ | n
  · simp [seriesAll, coeff_X_pow_mul']
  · simp [seriesAll, coeff_X_pow_mul']
  · change coeff (n + 2) seriesAll = coeff (n + 2) _
    rw [coeff_X_pow_mul]
    simp only [map_add, seriesAll, variableSeriesAll, coeff_mk, coeff_square, countAll_succ_succ,
      Nat.cast_add, Nat.cast_one]

theorem variableSeriesAll_eq : variableSeriesAll = (1 - X)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp)).2
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp [variableSeriesAll, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [variableSeriesAll, coeff_succ_mul_X, coeff_one]

theorem variableSeries_eq (m : Nat) : variableSeries m = (1 - X ^ m) * (1 - X)⁻¹ := by
  rw [← variableSeriesAll_eq, sub_mul, one_mul]
  ext n
  simp only [variableSeries, map_sub, coeff_mk, coeff_X_pow_mul', variableSeriesAll]
  by_cases h : n < m
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

private theorem quadratic_iff (f : Nat → PowerSeries ℚ) (m : Nat) :
    X ^ 2 * f m ^ 2 - f m + X ^ 2 * ((1 - X ^ m) * (1 - X)⁻¹) + X ^ 2 * f (m + 1) = 0 ↔
      f m = X ^ 2 * (variableSeries m + f (m + 1) + f m ^ 2) := by
  rw [variableSeries_eq]
  constructor <;> intro h <;> linear_combination -h

private theorem quadraticAll_iff (f : PowerSeries ℚ) :
    X ^ 2 * f ^ 2 - (1 - X ^ 2) * f + X ^ 2 * (1 - X)⁻¹ = 0 ↔
      f = X ^ 2 * (variableSeriesAll + f + f ^ 2) := by
  rw [variableSeriesAll_eq]
  constructor <;> intro h <;> linear_combination -h

theorem series_quadratic (m : Nat) :
    X ^ 2 * series m ^ 2 - series m + X ^ 2 * ((1 - X ^ m) * (1 - X)⁻¹) +
      X ^ 2 * series (m + 1) = 0 :=
  (quadratic_iff series m).2 (series_eq m)

theorem seriesAll_quadratic :
    X ^ 2 * seriesAll ^ 2 - (1 - X ^ 2) * seriesAll + X ^ 2 * (1 - X)⁻¹ = 0 :=
  (quadraticAll_iff seriesAll).2 seriesAll_eq

/-- Each coefficient on the right uses only lower degrees across the whole
family, even when the abstraction term increases the context. -/
private theorem guarded_family_unique (v f g : Nat → PowerSeries ℚ)
    (hf : ∀ m, f m = X ^ 2 * (v m + f (m + 1) + f m ^ 2))
    (hg : ∀ m, g m = X ^ 2 * (v m + g (m + 1) + g m ^ 2)) : f = g := by
  funext m
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rw [hf m, hg m, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with hn
    · have hs : coeff (n - 2) (f m ^ 2) = coeff (n - 2) (g m ^ 2) := by
        rw [pow_two, pow_two, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_antidiagonal.mp hp
        rw [ih p.1 (by lia) m, ih p.2 (by lia) m]
      simp only [map_add, ih (n - 2) (by lia) (m + 1), hs]
    · rfl

theorem existsUnique_series :
    ∃! f : Nat → PowerSeries ℚ, ∀ m,
      X ^ 2 * f m ^ 2 - f m + X ^ 2 * ((1 - X ^ m) * (1 - X)⁻¹) + X ^ 2 * f (m + 1) = 0 :=
  ⟨series, series_quadratic, fun f hf =>
    guarded_family_unique variableSeries f series (fun m => (quadratic_iff f m).1 (hf m)) series_eq⟩

theorem existsUnique_seriesAll :
    ∃! f : PowerSeries ℚ, X ^ 2 * f ^ 2 - (1 - X ^ 2) * f + X ^ 2 * (1 - X)⁻¹ = 0 := by
  refine ⟨seriesAll, seriesAll_quadratic, fun f hf => ?_⟩
  have h := guarded_family_unique (fun _ => variableSeriesAll) (fun _ => f) (fun _ => seriesAll)
    (fun _ => (quadraticAll_iff f).1 hf) (fun _ => seriesAll_eq)
  exact congrFun h 0

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.SeriesProofs
