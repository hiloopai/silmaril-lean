module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Series.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Counting.Series

/-! The formal generating function equations from Grygiel and Lescanne, §§4–5. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

open PowerSeries

@[simp] theorem coeff_series (m n : Nat) : coeff n (series m) = count m n := coeff_mk _ _

@[simp] theorem coeff_seriesAll (n : Nat) : coeff n seriesAll = countAll n := coeff_mk _ _

/-- Section 5's stabilization at degree `n`, including degrees zero and one. -/
theorem coeff_series_eq_seriesAll (m n : Nat) (h : n - 1 ≤ m) :
    coeff n (series m) = coeff n seriesAll := by
  simp [count_eq_countAll m n (by lia)]

/-- Section 5's diagonal identity `[z^n] S_n = [z^n] S_∞`. -/
theorem coeff_series_diagonal (n : Nat) : coeff n (series n) = coeff n seriesAll :=
  coeff_series_eq_seriesAll n n (Nat.sub_le _ _)

@[simp] theorem constantCoeff_series (m : Nat) : constantCoeff (series m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

@[simp] theorem constantCoeff_seriesAll : constantCoeff seriesAll = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

/-- Section 4's fixed-context equation in recurrence form. -/
theorem series_eq (m : Nat) :
    series m = X ^ 2 * (variableSeries m + series (m + 1) + series m ^ 2) :=
  SeriesProofs.series_eq m

/-- Section 5's unrestricted equation in recurrence form. -/
theorem seriesAll_eq :
    seriesAll = X ^ 2 * (variableSeriesAll + seriesAll + seriesAll ^ 2) :=
  SeriesProofs.seriesAll_eq

/-- The unrestricted variable series is the formal geometric series. -/
theorem variableSeriesAll_eq : variableSeriesAll = (1 - X)⁻¹ :=
  SeriesProofs.variableSeriesAll_eq

/-- The fixed-context variable series is the geometric series truncated before degree `m`. -/
theorem variableSeries_eq (m : Nat) : variableSeries m = (1 - X ^ m) * (1 - X)⁻¹ :=
  SeriesProofs.variableSeries_eq m

/-- Equation (3) in Section 4, with `1 - X` inverted in `PowerSeries ℚ`. -/
theorem series_quadratic (m : Nat) :
    X ^ 2 * series m ^ 2 - series m + X ^ 2 * ((1 - X ^ m) * (1 - X)⁻¹) +
      X ^ 2 * series (m + 1) = 0 :=
  SeriesProofs.series_quadratic m

/-- Section 5's unrestricted quadratic, as determined by the coefficient recurrence. -/
theorem seriesAll_quadratic :
    X ^ 2 * seriesAll ^ 2 - (1 - X ^ 2) * seriesAll + X ^ 2 * (1 - X)⁻¹ = 0 :=
  SeriesProofs.seriesAll_quadratic

/-- The fixed-context equations determine the whole family simultaneously.
The factor `X ^ 2` forces the constant coefficient of every solution to be zero. -/
theorem existsUnique_series :
    ∃! f : Nat → PowerSeries ℚ, ∀ m,
      X ^ 2 * f m ^ 2 - f m + X ^ 2 * ((1 - X ^ m) * (1 - X)⁻¹) + X ^ 2 * f (m + 1) = 0 :=
  SeriesProofs.existsUnique_series

/-- The unrestricted equation has exactly one formal solution.
The factor `X ^ 2` forces its constant coefficient to be zero. -/
theorem existsUnique_seriesAll :
    ∃! f : PowerSeries ℚ, X ^ 2 * f ^ 2 - (1 - X ^ 2) * f + X ^ 2 * (1 - X)⁻¹ = 0 :=
  SeriesProofs.existsUnique_seriesAll

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
