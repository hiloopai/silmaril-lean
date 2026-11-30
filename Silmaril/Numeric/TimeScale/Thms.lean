module

public import Silmaril.Numeric.TimeScale.Defs
import Silmaril.Proofs.Numeric.TimeScale.Conversion

/-! # Exact scale relations, UTC round trips, and data support -/

public section

namespace Silmaril.Numeric.TimeScale

@[simp] theorem taiGPS_epoch : taiGPS gpsEpochTAI = ⟨0⟩ :=
  congrArg Reading.mk (sub_self _)

/-- Bringing the GPS reading onto the 1970 calendar origin yields the exact
    conventional 19-second difference. -/
theorem taiGPS_calendar (t : TAI) :
    (taiGPS t).seconds + 315964800 = t.seconds - taiMinusGPS := by
  change t.seconds - (315964800 + taiMinusGPS) + 315964800 = _
  rw [add_comm (315964800 : ℝ), ← sub_sub, sub_add_cancel]

@[simp] theorem taiTTTAI_seconds (t : TAI) :
    (taiTTTAI t).seconds = t.seconds + 32184 / 1000 := rfl

theorem UTCData.toTAI_eq_some_iff (data : UTCData) {label : UnixClock.CivilLabel} {t : TAI} :
    data.toTAI? label = some t ↔
      data.window.Contains t ∧ data.schedule.toTAI? label = some t.seconds :=
  Proofs.Numeric.TimeScale.utcToTAI_eq_some_iff data

theorem UTCData.roundtrip (data : UTCData) {label : UnixClock.CivilLabel} {t : TAI} :
    data.toTAI? label = some t ↔ data.ofTAI? t = some label :=
  Proofs.Numeric.TimeScale.utc_roundtrip data

theorem OffsetData.at?_outside {quantity : Correction} (data : OffsetData quantity) {t : TAI}
    (h : ¬ data.window.Contains t) : data.at? t = none := by
  simp [OffsetData.at?, h]

/-- At a covered epoch, an assumed error bound on UT1 minus TAI transfers to
    the converted UT1 coordinate, both in seconds. -/
theorem EarthOrientation.ut1_error_le (data : EarthOrientation) {t : TAI} {offset : Sourced ℝ}
    {reading : Sourced UT1} {reference : UT1} {ε : ℝ}
    (hoffset : data.at? t = some offset) (hreading : data.ut1? t = some reading)
    (hε : |offset.value - (reference.seconds - t.seconds)| ≤ ε) :
    |reading.value.seconds - reference.seconds| ≤ ε :=
  Proofs.Numeric.TimeScale.ut1_error_le data hoffset hreading hε

end Silmaril.Numeric.TimeScale
