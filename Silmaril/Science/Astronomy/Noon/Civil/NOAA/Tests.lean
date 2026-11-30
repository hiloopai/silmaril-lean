module

import Silmaril.Science.Astronomy.Noon.Civil.NOAA.Defs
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

end Silmaril.Science.Astronomy.Noon.Civil.Tests
