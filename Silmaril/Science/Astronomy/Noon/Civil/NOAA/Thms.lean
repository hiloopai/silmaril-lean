module

public import Silmaril.Science.Astronomy.Noon.Civil.NOAA.Defs
import Silmaril.Proofs.Science.Astronomy.Noon.NOAA

/-! # NOAA error budgets in seconds for noon comparisons -/

public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Numeric.TimeScale (EarthOrientation TAI)
open EquationOfTime

/-- The same-instant phase error using the exact mean-solar conversion. -/
theorem NOAAFit.exact_seconds_error_le {sun : SolarPhases TAI} {epoch : TAI} {argument : CalendarArgument}
    (fit : NOAAFit sun epoch argument) :
    |60 * sun.apparentMinusMeanMinutes epoch - 60 * noaaMinutes argument.fractionalYear| ≤
      fit.exactErrorSeconds :=
  Proofs.Science.Astronomy.Noon.NOAA.exact_seconds_error_le fit

/-- The same-instant error for the printed series includes rounding of its minutes multiplier. -/
theorem NOAAFit.published_seconds_error_le {sun : SolarPhases TAI} {epoch : TAI} {argument : CalendarArgument}
    (fit : NOAAFit sun epoch argument) :
    |60 * sun.apparentMinusMeanMinutes epoch - 60 * noaaPublishedMinutes argument.fractionalYear| ≤
      fit.publishedErrorSeconds :=
  Proofs.Science.Astronomy.Noon.NOAA.published_seconds_error_le fit

/-- The difference estimated with a frozen NOAA sample has separate error terms
    for the civil mismatch, UT1 correction, event EOT, EOT variation and event residual. -/
theorem TAIReference.noaa_frozenDifference_error_le {reference : TAIReference} {eop : EarthOrientation}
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
      m + u + fit.publishedErrorSeconds + v + r :=
  Proofs.Science.Astronomy.Noon.NOAA.noaa_frozenDifference_error_le fit sampled day civil model estimatedMismatch
    hm hu heot hv hr

end Silmaril.Science.Astronomy.Noon.Civil
