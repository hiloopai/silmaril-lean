module

import Silmaril.Science.GNSS.Platform.Defs
import Silmaril.Science.GNSS.Defs
import Silmaril.Numeric.GNSS.Defs

namespace Silmaril.Science.GNSS.Platform

open GNSS.Fix (Referenced)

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
  ept := some (1 / 4)

example : (tpv.project.reading.position.toOption.map (fun (fix : Fix) => fix.value.heights)) =
    some [⟨-8, .gpsdEllipsoid⟩, ⟨3, .gpsdMeanSeaLevel⟩] ∧
    tpv.project.status = some .rtkFloat ∧
    tpv.project.reading.time.toOption.map Referenced.value = some ⟨41 / 4⟩ ∧
    tpv.project.timeAccuracy = some ⟨1 / 4, .unspecified⟩ := by decide +kernel

-- LATLON_SET can be present with only longitude in the selected libgps decoder.
example : ({ tpv with latitude := none }).position = .error .missing := rfl

example : ({ tpv with set := { tpv.set with latLon := false } }).position = .error .missing := rfl

example : ({ tpv with modeCode := 2 }).position.toOption.map (fun (fix : Fix) => fix.value.heights) = some [] := by decide +kernel

example : ({ tpv with timeSeconds := 0 }).date = .error .missing ∧
    ({ tpv with timeNanosecond := 1000000000 }).date = .error .invalid := ⟨rfl, rfl⟩

-- Method and date survive a time-only report. There is no position projection.
example :
    let report := ({ tpv with modeCode := 1, statusCode := 7 }).project
    report.reading.position = .error .noFix ∧ report.status = some .timeOnly ∧
      report.reading.time.toOption.map Referenced.value = some ⟨41 / 4⟩ :=
  ⟨rfl, rfl, by decide +kernel⟩

private def android : AndroidLocation 1 where
  coordinate := ⟨45, -90⟩
  timeMillisSince1970 := 10250
  elapsedRealtime := ⟨300⟩
  accuracyMeters := some 4

example : android.project.reading.position.toOption.map (fun (fix : Fix) => fix.value.heights) = some [] ∧
    ({ android with altitudeMeters := some 0 }).project.reading.position.toOption.map (fun (fix : Fix) => fix.value.heights) =
      some [⟨0, .wgs84Ellipsoid⟩] ∧
    android.project.reading.position.toOption.bind (fun (fix : Fix) => fix.value.horizontalAccuracy) =
      some ⟨4, .horizontalRadius, .probability (68 / 100)⟩ :=
  by decide +kernel

example :
    let later := ({ android with timeMillisSince1970 := 9750, elapsedRealtime := ⟨800⟩ }).project
    later.elapsedRealtime.difference android.project.elapsedRealtime = 500 ∧
      later.reading.time.toOption.map Referenced.value = some ⟨39 / 4⟩ ∧
      android.project.reading.time.toOption.map Referenced.value = some ⟨41 / 4⟩ := by decide +kernel

private def apple : CLLocation where
  coordinate := some ⟨45, -90⟩
  altitudeMeters := -5
  ellipsoidalAltitudeMeters := 3
  horizontalAccuracyMeters := 4
  verticalAccuracyMeters := 6
  dateSecondsSince1970 := 41 / 4

example : ({ apple with horizontalAccuracyMeters := -1 }).project.position = .error .invalid ∧
    ({ apple with coordinate := none }).project.position = .error .invalid ∧
    ({ apple with verticalAccuracyMeters := 0 }).project.position.toOption.map
      (fun (fix : Fix) => fix.value.heights) = some [] :=
  ⟨rfl, rfl, by decide +kernel⟩

example : apple.project.position.toOption.map (fun (fix : Fix) => fix.value.heights) =
    some [⟨-5, .coreLocationMeanSeaLevel⟩, ⟨3, .wgs84Ellipsoid⟩] ∧
    apple.project.position.toOption.bind (fun (fix : Fix) => fix.value.horizontalAccuracy) =
      some ⟨4, .horizontalRadius, .unspecified⟩ ∧
    apple.project.position.toOption.bind (fun (fix : Fix) => fix.value.verticalAccuracy) =
      some ⟨6, .verticalHalfInterval, .approximateProbability (68 / 100)⟩ ∧
    apple.project.time.toOption.map Referenced.value = some ⟨41 / 4⟩ := by decide +kernel

example {Frame : Type} {_frame : Frame} (_fix : Fix) : True := by
  fail_if_success have _cartesian : GNSS.Position _frame := _fix.value.coordinate
  trivial

example (_epoch : EpochReading .androidLocation) (_later : BootReading 2) : True := by
  fail_if_success have _gpsWeek : Numeric.GNSS.WeekTime .gps := _epoch
  fail_if_success have _elapsed := _later.difference android.elapsedRealtime
  fail_if_success have _boot : BootReading 2 := _epoch
  trivial

end Silmaril.Science.GNSS.Platform
