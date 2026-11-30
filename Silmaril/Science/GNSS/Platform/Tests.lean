module

import Silmaril.Science.GNSS.Platform.Defs
import Silmaril.Science.GNSS.Defs
import Silmaril.Numeric.GNSS.Defs

namespace Silmaril.Science.GNSS.Platform

private def tpv : GpsdFix where
  set := {
    time := true
    mode := true
    status := true
    latLon := true
    altitude := true
    verticalError := true
    timeError := true
  }
  modeCode := 3
  statusCode := 4
  timeSeconds := 10
  timeNanosecond := 250000000
  latitude := some 45
  longitude := some (-90)
  altHAE := some (-8)
  altMSL := some 3
  eph := some 4
  epv := some 6
  ept := some (1/4)

example : (tpv.project.reading.fix.map Fix.heights) =
    some [⟨-8, .gpsdEllipsoid⟩, ⟨3, .gpsdMeanSeaLevel⟩] ∧
    tpv.project.status = some .rtkFloat ∧
    tpv.project.reading.epoch = some ⟨41/4⟩ ∧
    tpv.project.timeUncertaintySeconds = some (1/4) := by decide +kernel

-- LATLON_SET can be present with only longitude in the selected libgps decoder.
example : ({ tpv with latitude := none }).fix? = none := by decide +kernel

example : ({ tpv with set := { tpv.set with latLon := false } }).fix? = none := by decide +kernel

example : ({ tpv with modeCode := 2 }).fix?.map Fix.heights = some [] := by decide +kernel

example : ({ tpv with timeSeconds := 0 }).epoch? = none ∧
    ({ tpv with timeNanosecond := 1000000000 }).epoch? = none := by decide +kernel

-- Method and date survive a time-only report. There is no position projection.
example :
    let report := ({ tpv with modeCode := 1, statusCode := 7 }).project
    report.reading.fix = none ∧ report.status = some .timeOnly ∧
      report.reading.epoch = some ⟨41/4⟩ := by decide +kernel

private def android : AndroidLocation 1 where
  coordinate := ⟨45, -90⟩
  timeMillisSince1970 := 10250
  elapsedRealtime := ⟨300⟩
  accuracyMeters := some 4

example : android.project.reading.fix.map Fix.heights = some [] ∧
    ({ android with altitudeMeters := some 0 }).project.reading.fix.map Fix.heights =
      some [⟨0, .wgs84Ellipsoid⟩] ∧
    android.project.reading.fix.bind Fix.horizontalAccuracy = some ⟨4, .horizontalRadius68⟩ :=
  by decide +kernel

example :
    let later := ({ android with timeMillisSince1970 := 9750, elapsedRealtime := ⟨800⟩ }).project
    later.elapsedRealtime.difference android.project.elapsedRealtime = 500 ∧
      later.reading.epoch = some ⟨39/4⟩ ∧ android.project.reading.epoch = some ⟨41/4⟩ := by decide +kernel

private def apple : CLLocation where
  coordinate := some ⟨45, -90⟩
  altitudeMeters := -5
  ellipsoidalAltitudeMeters := 3
  horizontalAccuracyMeters := 4
  verticalAccuracyMeters := 6
  dateSecondsSince1970 := 41/4

example : ({ apple with horizontalAccuracyMeters := -1 }).project.fix = none ∧
    ({ apple with coordinate := none }).project.fix = none ∧
    ({ apple with verticalAccuracyMeters := 0 }).project.fix.map Fix.heights = some [] := by decide +kernel

example : apple.project.fix.map Fix.heights =
    some [⟨-5, .coreLocationMeanSeaLevel⟩, ⟨3, .wgs84Ellipsoid⟩] ∧
    apple.project.fix.bind Fix.horizontalAccuracy =
      some ⟨4, .horizontalRadiusUnspecifiedConfidence⟩ ∧
    apple.project.fix.bind Fix.verticalAccuracy = some ⟨6, .verticalHalfIntervalApprox68⟩ ∧
    apple.project.epoch = some ⟨41/4⟩ := by decide +kernel

example {Frame : Type} {_frame : Frame} (_fix : Fix) : True := by
  fail_if_success have _cartesian : GNSS.Position _frame := _fix.coordinate
  trivial

example (_epoch : EpochReading .androidLocation) (_later : BootReading 2) : True := by
  fail_if_success have _gpsWeek : Numeric.GNSS.WeekTime .gps := _epoch
  fail_if_success have _elapsed := _later.difference android.elapsedRealtime
  fail_if_success have _boot : BootReading 2 := _epoch
  trivial

end Silmaril.Science.GNSS.Platform
