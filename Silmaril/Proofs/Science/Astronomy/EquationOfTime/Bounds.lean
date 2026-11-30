module

public import Silmaril.Science.Astronomy.EquationOfTime.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.Astronomy.EquationOfTime

open Real Silmaril.Science.Astronomy.EquationOfTime

theorem apparentMinusMeanMinutes_mem {Instant : Type*} (sun : SolarPhases Instant)
    (t : Instant) : sun.apparentMinusMeanMinutes t ∈ Set.Ioc (-720 : ℝ) 720 := by
  have h := Real.Angle.toReal_mem_Ioc (sun.apparentMinusMeanPhase t)
  change -π < _ ∧ _ ≤ π at h
  have hfactor : 0 < minutesPerRadian := div_pos (by norm_num) pi_pos
  have hhalf : minutesPerRadian * π = 720 := div_mul_cancel₀ 720 pi_ne_zero
  change -720 < minutesPerRadian * _ ∧ minutesPerRadian * _ ≤ 720
  constructor
  · rw [← hhalf, ← mul_neg]
    exact mul_lt_mul_of_pos_left h.1 hfactor
  · rw [← hhalf]
    exact mul_le_mul_of_nonneg_left h.2 hfactor.le

theorem wrapRadians_eq_self_of_branch {estimate lift radius : ℝ}
    (hbranch : ScalarBranch estimate radius) (hlift : |lift - estimate| ≤ radius) :
    wrapRadians lift = lift := by
  have hlift' : |lift| < π := calc
    |lift| = |estimate + (lift - estimate)| := by rw [add_comm estimate, sub_add_cancel]
    _ ≤ |estimate| + |lift - estimate| := abs_add_le ..
    _ ≤ |estimate| + radius := add_le_add le_rfl hlift
    _ < π := hbranch
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hlift').1, (abs_lt.mp hlift').2.le⟩

theorem fractionalYear_error (a b : CalendarArgument) (hyear : a.leapYear = b.leapYear) :
    |a.fractionalYear - b.fractionalYear| ≤ (2 * π / (a.daysInYear : ℝ)) *
      (|(a.dayOfYear : ℝ) - (b.dayOfYear : ℝ)| + |a.hour - b.hour| / 24) := by
  have hdays : a.daysInYear = b.daysInYear := by simp [CalendarArgument.daysInYear, hyear]
  have hpos : 0 < (a.daysInYear : ℝ) := by
    cases h : a.leapYear <;> norm_num [CalendarArgument.daysInYear, h]
  unfold CalendarArgument.fractionalYear
  rw [← hdays, ← mul_sub, abs_mul, abs_of_pos (div_pos two_pi_pos hpos)]
  have harg : (a.dayOfYear : ℝ) - 1 + (a.hour - 12) / 24 -
      ((b.dayOfYear : ℝ) - 1 + (b.hour - 12) / 24) =
      ((a.dayOfYear : ℝ) - (b.dayOfYear : ℝ)) + (a.hour - b.hour) / 24 := by ring
  rw [harg]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg two_pi_pos.le hpos.le)
  simpa only [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] using
    abs_add_le ((a.dayOfYear : ℝ) - (b.dayOfYear : ℝ)) ((a.hour - b.hour) / 24)

private theorem abs_five_terms_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := calc
  _ ≤ |a + b + c + d| + |e| := abs_add_le ..
  _ ≤ |a + b + c| + |d| + |e| := add_le_add (abs_add_le ..) le_rfl
  _ ≤ |a + b| + |c| + |d| + |e| := by gcongr; exact abs_add_le ..
  _ ≤ _ := by gcongr; exact abs_add_le ..

private theorem abs_mul_le_bound (c y bound : ℝ) (h : |y| ≤ bound) : |c * y| ≤ |c| * bound := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

private theorem abs_mul_le_coefficient (c y : ℝ) (h : |y| ≤ 1) : |c * y| ≤ |c| := by
  simpa only [mul_one] using abs_mul_le_bound c y 1 h

theorem harmonicRadians_abs_le (c : Coefficients) (γ : ℝ) :
    |harmonicRadians c γ| ≤ c.magnitude := calc
  _ ≤ |c.constant| + |c.cos1 * cos γ| + |c.sin1 * sin γ| +
      |c.cos2 * cos (2 * γ)| + |c.sin2 * sin (2 * γ)| := abs_five_terms_le ..
  _ ≤ _ := by
    unfold Coefficients.magnitude
    gcongr ?_ + ?_ + ?_ + ?_ + ?_
    · exact le_rfl
    · exact abs_mul_le_coefficient _ _ (abs_cos_le_one _)
    · exact abs_mul_le_coefficient _ _ (abs_sin_le_one _)
    · exact abs_mul_le_coefficient _ _ (abs_cos_le_one _)
    · exact abs_mul_le_coefficient _ _ (abs_sin_le_one _)

theorem harmonicRadians_coefficient_error (c d : Coefficients) (γ : ℝ) :
    |harmonicRadians c γ - harmonicRadians d γ| ≤ c.distance d := by
  have h : harmonicRadians c γ - harmonicRadians d γ =
      (c.constant - d.constant) + (c.cos1 - d.cos1) * cos γ + (c.sin1 - d.sin1) * sin γ +
        (c.cos2 - d.cos2) * cos (2 * γ) + (c.sin2 - d.sin2) * sin (2 * γ) := by
    unfold harmonicRadians
    ring
  rw [h]
  exact harmonicRadians_abs_le
    ⟨c.constant - d.constant, c.cos1 - d.cos1, c.sin1 - d.sin1,
      c.cos2 - d.cos2, c.sin2 - d.sin2⟩ γ

theorem harmonicRadians_argument_error (c : Coefficients) (γ γ' : ℝ) :
    |harmonicRadians c γ - harmonicRadians c γ'| ≤ c.argumentSensitivity * |γ - γ'| := by
  have h : harmonicRadians c γ - harmonicRadians c γ' =
      0 + c.cos1 * (cos γ - cos γ') + c.sin1 * (sin γ - sin γ') +
        c.cos2 * (cos (2 * γ) - cos (2 * γ')) + c.sin2 * (sin (2 * γ) - sin (2 * γ')) := by
    unfold harmonicRadians
    ring
  have h₂ : |2 * γ - 2 * γ'| = 2 * |γ - γ'| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  calc
    _ ≤ |(0 : ℝ)| + |c.cos1 * (cos γ - cos γ')| + |c.sin1 * (sin γ - sin γ')| +
          |c.cos2 * (cos (2 * γ) - cos (2 * γ'))| + |c.sin2 * (sin (2 * γ) - sin (2 * γ'))| :=
        abs_five_terms_le ..
    _ ≤ 0 + |c.cos1| * |γ - γ'| + |c.sin1| * |γ - γ'| +
          |c.cos2| * (2 * |γ - γ'|) + |c.sin2| * (2 * |γ - γ'|) := by
        simp only [abs_zero, ← h₂]
        gcongr ?_ + ?_ + ?_ + ?_ + ?_
        · exact le_rfl
        · exact abs_mul_le_bound _ _ _ (abs_cos_sub_cos_le ..)
        · exact abs_mul_le_bound _ _ _ (abs_sin_sub_sin_le ..)
        · exact abs_mul_le_bound _ _ _ (abs_cos_sub_cos_le ..)
        · exact abs_mul_le_bound _ _ _ (abs_sin_sub_sin_le ..)
    _ = _ := by unfold Coefficients.argumentSensitivity; ring

theorem noaaRadians_abs_le (γ : ℝ) : |noaaRadians γ| ≤ 0.089484 := by
  have h : noaaCoefficients.magnitude = 0.089484 := by
    norm_num [Coefficients.magnitude, noaaCoefficients, abs_of_nonneg, abs_of_nonpos]
  rw [← h]
  exact harmonicRadians_abs_le noaaCoefficients γ

theorem noaa_argumentSensitivity : noaaCoefficients.argumentSensitivity = 0.144873 := by
  norm_num [Coefficients.argumentSensitivity, noaaCoefficients, abs_of_nonneg, abs_of_nonpos]

theorem noaaRadians_error {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual) :
    |lift - noaaRadians γ| ≤ noaaErrorBudget δγ δc δr := by
  have hdecompose : lift - noaaRadians γ =
      (harmonicRadians reference γRef - noaaRadians γRef) +
        (noaaRadians γRef - noaaRadians γ) + residual := by rw [hmodel]; ring
  have hcoeff := (harmonicRadians_coefficient_error reference noaaCoefficients γRef).trans hc
  have harg : |noaaRadians γRef - noaaRadians γ| ≤ noaaCoefficients.argumentSensitivity * δγ :=
    (harmonicRadians_argument_error noaaCoefficients γRef γ).trans
      (mul_le_mul_of_nonneg_left hγ (by rw [noaa_argumentSensitivity]; norm_num))
  rw [hdecompose]
  calc
    _ ≤ |harmonicRadians reference γRef - noaaRadians γRef +
            (noaaRadians γRef - noaaRadians γ)| + |residual| := abs_add_le ..
    _ ≤ |harmonicRadians reference γRef - noaaRadians γRef| +
          |noaaRadians γRef - noaaRadians γ| + |residual| := add_le_add (abs_add_le ..) le_rfl
    _ ≤ δc + noaaCoefficients.argumentSensitivity * δγ + δr :=
      add_le_add (add_le_add hcoeff harg) hr
    _ = _ := by unfold noaaErrorBudget; ring

theorem apparentMinusMeanMinutes_error {Instant : Type*} (sun : SolarPhases Instant) (t : Instant)
    {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hphase : sun.apparentMinusMeanPhase t = (lift : Real.Angle))
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual)
    (hbranch : ScalarBranch (noaaRadians γ) (noaaErrorBudget δγ δc δr)) :
    |sun.apparentMinusMeanMinutes t - noaaMinutes γ| ≤ minutesPerRadian * noaaErrorBudget δγ δc δr := by
  have herror := noaaRadians_error hγ hc hr hmodel
  have hwrap := wrapRadians_eq_self_of_branch hbranch herror
  unfold SolarPhases.apparentMinusMeanMinutes noaaMinutes
  rw [hphase, show (lift : Real.Angle).toReal = lift from hwrap]
  unfold radiansToMinutes
  have hfactor : 0 ≤ minutesPerRadian := div_nonneg (by norm_num) pi_pos.le
  rw [← mul_sub, abs_mul, abs_of_nonneg hfactor]
  exact mul_le_mul_of_nonneg_left herror hfactor

theorem noaaPublishedMinutes_rounding (γ : ℝ) :
    |noaaMinutes γ - noaaPublishedMinutes γ| ≤ |minutesPerRadian - 229.18| * 0.089484 := by
  rw [noaaMinutes, radiansToMinutes, noaaPublishedMinutes, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (noaaRadians_abs_le γ) (abs_nonneg _)

theorem apparentMinusMeanMinutes_published_error {Instant : Type*}
    (sun : SolarPhases Instant) (t : Instant)
    {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hphase : sun.apparentMinusMeanPhase t = (lift : Real.Angle))
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual)
    (hbranch : ScalarBranch (noaaRadians γ) (noaaErrorBudget δγ δc δr)) :
    |sun.apparentMinusMeanMinutes t - noaaPublishedMinutes γ| ≤
      minutesPerRadian * noaaErrorBudget δγ δc δr + |minutesPerRadian - 229.18| * 0.089484 := calc
  _ ≤ |sun.apparentMinusMeanMinutes t - noaaMinutes γ| +
        |noaaMinutes γ - noaaPublishedMinutes γ| := abs_sub_le ..
  _ ≤ _ := add_le_add (apparentMinusMeanMinutes_error sun t hphase hγ hc hr hmodel hbranch)
    (noaaPublishedMinutes_rounding γ)

end Silmaril.Proofs.Science.Astronomy.EquationOfTime
