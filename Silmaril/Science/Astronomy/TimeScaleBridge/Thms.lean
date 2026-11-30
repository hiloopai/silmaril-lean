module

public import Silmaril.Science.Astronomy.TimeScaleBridge.Defs
import Silmaril.Science.Astronomy.Foundation.Thms
import Silmaril.Numeric.TimeScale.Thms
import Mathlib.Tactic.NormNum

/-! # Coverage, provenance, and UT1 error in astronomy epoch days -/

public section

namespace Silmaril.Science.Astronomy.TimeScaleBridge

open Silmaril.Numeric

/-- The epoch lookup has exactly the same support as the underlying UT1 lookup. -/
theorem ut1?_eq_none_iff (data : TimeScale.EarthOrientation) (t : TimeScale.TAI) :
    ut1? data t = none ↔ data.ut1? t = none := by
  simp [ut1?]

/-- A successful lookup retains the source and origin through `Sourced.map`. -/
theorem ut1?_eq_some {data : TimeScale.EarthOrientation} {t : TimeScale.TAI}
    {reading : TimeScale.Sourced TimeScale.UT1} (h : data.ut1? t = some reading) :
    ut1? data t = some (reading.map ut1) := by
  simp [ut1?, h]

/-- A bound in UT1 seconds becomes a bound in days on the same scale. -/
theorem ut1_days_error_le {reading reference : TimeScale.UT1} {ε : ℝ}
    (h : |reading.seconds - reference.seconds| ≤ ε) :
    |(ut1 reading).days - (ut1 reference).days| ≤ ε / 86400 := by
  have hday : (0 : ℝ) < 86400 := by norm_num
  rw [ut1, ut1, epoch_days_sub_ofSecondsSince1970, abs_div, abs_of_pos hday]
  exact div_le_div_of_nonneg_right h hday.le

/-- At one physical instant, a bound on the UT1 minus TAI correction transfers
to the epoch returned by the bridge, in days. -/
theorem ut1_lookup_error_le (data : TimeScale.EarthOrientation) {t : TimeScale.TAI}
    {offset : TimeScale.Sourced ℝ} {reading : TimeScale.Sourced TimeScale.UT1}
    {reference : TimeScale.UT1} {ε : ℝ}
    (hoffset : data.at? t = some offset) (hreading : data.ut1? t = some reading)
    (hε : |offset.value - (reference.seconds - t.seconds)| ≤ ε) :
    |(ut1 reading.value).days - (ut1 reference).days| ≤ ε / 86400 :=
  ut1_days_error_le (TimeScale.EarthOrientation.ut1_error_le data hoffset hreading hε)

end Silmaril.Science.Astronomy.TimeScaleBridge
