module

import Silmaril.Science.Astronomy.Noon.Civil.NOAA.Thms
import Silmaril.Science.Astronomy.Noon.Civil.Thms

namespace Silmaril.Science.Astronomy.Noon.Civil.Tests

open Silmaril.Numeric.TimeScale

-- A supported, same-instant calendar profile supplies the NOAA series, and the
-- comparison still requires a bound on the independently supplied event residual.
example (reference : TAIReference) (eop : EarthOrientation)
    (support : Set TAI) (argumentAt : TAI → EquationOfTime.CalendarArgument)
    (day : DayAssociation) (civil : CivilCandidate day.civilTarget) (event : ℝ)
    (sample : SolarSample) (m u r : ℝ)
    (h : reference.solarSample? eop (EOTProfile.noaa support argumentAt) event = some sample)
    (hm : |day.mismatch civil.offset| ≤ m) (hu : |sample.ut1Correction.value| ≤ u)
    (hr : |sample.model.residual day event| ≤ r) :
    |signedDifference civil event| ≤ m + u + (60 * 229.18 * 0.089484) + r :=
  signedDifference_abs_le_of_sample h day civil hm hu hr

-- Evaluating at the event itself sets the additional NOAA variation term to zero.
example {reference : TAIReference} {eop : EarthOrientation} {sun : EquationOfTime.SolarPhases TAI}
    {support : Set TAI} {argumentAt : TAI → EquationOfTime.CalendarArgument} {event : ℝ} {sample : SolarSample}
    (fit : NOAAFit sun (reference.toTAI event) (argumentAt (reference.toTAI event)))
    (sampled : reference.solarSample? eop (EOTProfile.noaa support argumentAt) event = some sample)
    (day : DayAssociation) (civil : CivilCandidate day.civilTarget) (model : SolarModel) (estimatedMismatch : ℝ)
    {m u r : ℝ}
    (hm : |day.mismatch civil.offset - estimatedMismatch| ≤ m)
    (hu : |model.ut1Correction event - sample.ut1Correction.value| ≤ u)
    (heot : model.eot event = 60 * sun.apparentMinusMeanMinutes (reference.toTAI event))
    (hr : |model.residual day event| ≤ r) :
    |signedDifference civil event - (estimatedMismatch + sample.ut1Correction.value + sample.eotSeconds)| ≤
      m + u + fit.publishedErrorSeconds + r := by
  have bound := TAIReference.noaa_frozenDifference_error_le fit sampled day civil model estimatedMismatch
    (v := 0) hm hu heot (by simp [EOTProfile.noaa]) hr
  simpa only [add_zero] using bound

end Silmaril.Science.Astronomy.Noon.Civil.Tests
