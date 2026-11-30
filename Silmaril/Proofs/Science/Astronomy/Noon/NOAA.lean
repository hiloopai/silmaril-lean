module

public import Silmaril.Science.Astronomy.Noon.Civil.NOAA.Defs
import Silmaril.Science.Astronomy.Noon.Civil.Thms
import Silmaril.Science.Astronomy.Noon.Thms
import Silmaril.Science.Astronomy.EquationOfTime.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Silmaril.Proofs.Science.Astronomy.Noon.NOAA

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Noon Silmaril.Science.Astronomy.Noon.Civil
open Silmaril.Numeric.TimeScale (EarthOrientation TAI)
open EquationOfTime

public theorem exact_seconds_error_le {sun : SolarPhases TAI} {epoch : TAI} {argument : CalendarArgument}
    (fit : NOAAFit sun epoch argument) :
    |60 * sun.apparentMinusMeanMinutes epoch - 60 * noaaMinutes argument.fractionalYear| ≤
      fit.exactErrorSeconds := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
  exact mul_le_mul_of_nonneg_left
    (apparentMinusMeanMinutes_error sun epoch fit.phase_eq fit.argument_error fit.coefficient_error
      fit.residual_le fit.lift_eq fit.branch) (by norm_num)

public theorem published_seconds_error_le {sun : SolarPhases TAI} {epoch : TAI} {argument : CalendarArgument}
    (fit : NOAAFit sun epoch argument) :
    |60 * sun.apparentMinusMeanMinutes epoch - 60 * noaaPublishedMinutes argument.fractionalYear| ≤
      fit.publishedErrorSeconds := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
  exact mul_le_mul_of_nonneg_left
    (apparentMinusMeanMinutes_published_error sun epoch fit.phase_eq fit.argument_error fit.coefficient_error
      fit.residual_le fit.lift_eq fit.branch) (by norm_num)

public theorem noaa_frozenDifference_error_le {reference : TAIReference} {eop : EarthOrientation}
    {sun : SolarPhases TAI} {support : Set TAI} {argumentAt : TAI → CalendarArgument}
    {event sampledAt : ℝ} {sample : SolarSample}
    (fit : NOAAFit sun (reference.toTAI event) (argumentAt (reference.toTAI event)))
    (sampled : reference.solarSample? eop (EOTProfile.noaa support argumentAt) sampledAt = some sample)
    (day : DayAssociation) (civil : CivilCandidate day.civilTarget) (model : SolarModel) (estimatedMismatch : ℝ)
    {m u v r : ℝ}
    (hm : |day.mismatch civil.offset - estimatedMismatch| ≤ m)
    (hu : |model.ut1Correction event - sample.ut1Correction.value| ≤ u)
    (heot : model.eot event = 60 * sun.apparentMinusMeanMinutes (reference.toTAI event))
    (hv : |60 * noaaPublishedMinutes (argumentAt (reference.toTAI event)).fractionalYear -
      (EOTProfile.noaa support argumentAt).seconds (reference.toTAI sampledAt)| ≤ v)
    (hr : |model.residual day event| ≤ r) :
    |signedDifference civil event - (estimatedMismatch + sample.ut1Correction.value + sample.eotSeconds)| ≤
      m + u + fit.publishedErrorSeconds + v + r := by
  let eventEstimate := 60 * noaaPublishedMinutes (argumentAt (reference.toTAI event)).fractionalYear
  have hevent : |model.eot event - eventEstimate| ≤ fit.publishedErrorSeconds := by
    rw [heot]
    exact published_seconds_error_le fit
  have hfrozen : |eventEstimate - sample.eotSeconds| ≤ v := by
    rw [(TAIReference.solarSample_eq_some_iff.mp sampled).2.2]
    exact hv
  have he : |model.eot event - sample.eotSeconds| ≤ fit.publishedErrorSeconds + v := by
    rw [← sub_add_sub_cancel (model.eot event) eventEstimate sample.eotSeconds]
    exact (abs_add_le _ _).trans (add_le_add hevent hfrozen)
  rw [signedDifference_decompose]
  have regroup : day.mismatch civil.offset + model.ut1Correction event + model.eot event - model.residual day event -
      (estimatedMismatch + sample.ut1Correction.value + sample.eotSeconds) =
      (day.mismatch civil.offset - estimatedMismatch) + (model.ut1Correction event - sample.ut1Correction.value) +
        (model.eot event - sample.eotSeconds) + (-model.residual day event) := by ring
  rw [regroup]
  have h₁ := abs_add_le (day.mismatch civil.offset - estimatedMismatch)
    (model.ut1Correction event - sample.ut1Correction.value)
  have h₂ := abs_add_le ((day.mismatch civil.offset - estimatedMismatch) +
    (model.ut1Correction event - sample.ut1Correction.value)) (model.eot event - sample.eotSeconds)
  have h₃ := abs_add_le ((day.mismatch civil.offset - estimatedMismatch) +
    (model.ut1Correction event - sample.ut1Correction.value) + (model.eot event - sample.eotSeconds))
    (-model.residual day event)
  rw [abs_neg] at h₃
  linarith

end Silmaril.Proofs.Science.Astronomy.Noon.NOAA
