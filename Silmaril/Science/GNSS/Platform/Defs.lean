module

public import Init.Data.Rat.Basic
public import Silmaril.Numeric.Timestamp.Defs

/-! # Geodetic fixes and time readings from three location APIs

These are field-level snapshots of gpsd 3.25 libgps TPV reads, Android API 31
LocationManager locations, and iOS 17 CLLocation values. See
`docs/projects/gnss-platform-interfaces.md` for the decoding boundary.
-/

@[expose] public section

namespace Silmaril.Science.GNSS.Platform

open Numeric.Timestamp (TickUnit)

/-- Angular coordinates in degrees, with positive north and east. -/
structure Coordinate where
  latitudeDegrees : Rat
  longitudeDegrees : Rat
  deriving DecidableEq, Repr

def Coordinate.inRange (value : Coordinate) : Bool :=
  decide (-90 ≤ value.latitudeDegrees ∧ value.latitudeDegrees ≤ 90 ∧
    -180 ≤ value.longitudeDegrees ∧ value.longitudeDegrees ≤ 180)

inductive HorizontalDatum where
  | wgs84
  | reported (name : String)
  | unspecified
  deriving DecidableEq, Repr

inductive HeightReference where
  | wgs84Ellipsoid
  | gpsdEllipsoid
  | gpsdMeanSeaLevel
  | coreLocationMeanSeaLevel
  deriving DecidableEq, Repr

structure Height where
  meters : Rat
  reference : HeightReference
  deriving DecidableEq, Repr

inductive AccuracyMeaning where
  | gpsdHorizontalEstimate
  | gpsdVerticalEstimate
  | horizontalRadius68
  | verticalHalfInterval68
  | horizontalRadiusUnspecifiedConfidence
  | verticalHalfIntervalApprox68
  deriving DecidableEq, Repr

structure Accuracy where
  meters : Rat
  meaning : AccuracyMeaning
  deriving DecidableEq, Repr

/-- A checked geodetic position report. Each height retains its reported reference. -/
structure Fix where
  coordinate : Coordinate
  datum : HorizontalDatum
  heights : List Height
  horizontalAccuracy : Option Accuracy
  verticalAccuracy : Option Accuracy
  deriving DecidableEq, Repr

inductive Source where
  | gpsd | androidLocation | coreLocation
  deriving DecidableEq, Repr

/-- An API's date reading relative to 1970-01-01, indexed by its source.
The index retains the interpretation even when two numeric readings agree. -/
structure EpochReading (source : Source) where
  secondsSince1970 : Rat
  deriving DecidableEq, Repr

/-- A position and an epoch reading can be available independently in the API. -/
structure FixReport (source : Source) where
  fix : Option Fix
  epoch : Option (EpochReading source)
  deriving DecidableEq, Repr

/-- Change units while keeping the caller's source interpretation. -/
def EpochReading.ofTicks (source : Source) (unit : TickUnit) (ticks : Int) : EpochReading source :=
  ⟨mkRat (ticks * unit.nanosecondsPerTick) 1000000000⟩

/-- An estimate is usable as a distance when it is present and nonnegative. -/
def Accuracy.ofEstimate? (value : Option Rat) (meaning : AccuracyMeaning) : Option Accuracy := do
  let meters ← value
  if 0 ≤ meters then some ⟨meters, meaning⟩ else none

inductive GpsdMode where
  | notSeen | noFix | fix2D | fix3D
  | unrecognized (code : Int)
  deriving DecidableEq, Repr

def GpsdMode.ofCode : Int → GpsdMode
  | 0 => .notSeen
  | 1 => .noFix
  | 2 => .fix2D
  | 3 => .fix3D
  | code => .unrecognized code

/-- libgps status codes describe the fix method independently of dimensionality. -/
inductive GpsdStatus where
  | unknown | standaloneGps | differential | rtkFixed | rtkFloat
  | deadReckoning | gnssAndDeadReckoning | timeOnly | simulated
  | precisePositioningService
  | unrecognized (code : Int)
  deriving DecidableEq, Repr

def GpsdStatus.ofCode : Int → GpsdStatus
  | 0 => .unknown
  | 1 => .standaloneGps
  | 2 => .differential
  | 3 => .rtkFixed
  | 4 => .rtkFloat
  | 5 => .deadReckoning
  | 6 => .gnssAndDeadReckoning
  | 7 => .timeOnly
  | 8 => .simulated
  | 9 => .precisePositioningService
  | code => .unrecognized code

/-- Selected `gps_data_t.set` flags accompanying a successful TPV read. -/
structure GpsdSet where
  time : Bool := false
  timeError : Bool := false
  latLon : Bool := false
  altitude : Bool := false
  mode : Bool := false
  status : Bool := false
  verticalError : Bool := false

/-- Selected `gps_fix_t` fields. An unavailable or nonfinite double is decoded as `none`. -/
structure GpsdFix where
  set : GpsdSet
  modeCode : Int := 0
  statusCode : Int := 0
  timeSeconds : Int := 0
  timeNanosecond : Int := 0
  latitude : Option Rat := none
  longitude : Option Rat := none
  datum : String := ""
  altHAE : Option Rat := none
  altMSL : Option Rat := none
  eph : Option Rat := none
  epv : Option Rat := none
  ept : Option Rat := none

def GpsdFix.mode? (value : GpsdFix) : Option GpsdMode :=
  if value.set.mode then some (GpsdMode.ofCode value.modeCode) else none

def GpsdFix.status? (value : GpsdFix) : Option GpsdStatus :=
  if value.set.status then some (GpsdStatus.ofCode value.statusCode) else none

/-- Read the TPV client's date field when flagged and normalized.
This projection only checks the representation. -/
def GpsdFix.epoch? (value : GpsdFix) : Option (EpochReading .gpsd) :=
  if value.set.time && value.timeSeconds != 0 &&
      decide (0 ≤ value.timeNanosecond ∧ value.timeNanosecond < 1000000000) then
    some (EpochReading.ofTicks .gpsd .nanosecond
      (value.timeSeconds * 1000000000 + value.timeNanosecond))
  else none

/-- The reported `ept` estimate in seconds, with unspecified confidence. -/
def GpsdFix.timeUncertaintySeconds? (value : GpsdFix) : Option Rat := do
  let estimate ← value.ept
  if value.set.timeError && decide (0 ≤ estimate) then some estimate else none

def GpsdFix.fix? (value : GpsdFix) : Option Fix := do
  let mode ← value.mode?
  guard (mode == .fix2D || mode == .fix3D)
  let coordinate : Coordinate := ⟨← value.latitude, ← value.longitude⟩
  guard (value.set.latLon && coordinate.inRange)
  let heights := if mode == .fix3D && value.set.altitude then
    (value.altHAE.map (fun meters => Height.mk meters .gpsdEllipsoid)).toList ++
    (value.altMSL.map (fun meters => Height.mk meters .gpsdMeanSeaLevel)).toList
  else []
  return {
    coordinate
    datum := if value.datum.isEmpty then .unspecified else .reported value.datum
    heights
    horizontalAccuracy := Accuracy.ofEstimate? value.eph .gpsdHorizontalEstimate
    verticalAccuracy := if !heights.isEmpty && value.set.verticalError then
      Accuracy.ofEstimate? value.epv .gpsdVerticalEstimate else none
  }

structure GpsdReport where
  reading : FixReport .gpsd
  mode : Option GpsdMode
  status : Option GpsdStatus
  timeUncertaintySeconds : Option Rat

def GpsdFix.project (value : GpsdFix) : GpsdReport :=
  ⟨⟨value.fix?, value.epoch?⟩, value.mode?, value.status?, value.timeUncertaintySeconds?⟩

/-- Android elapsed realtime since system boot. The caller identifies the boot instance. -/
structure BootReading (boot : Nat) where
  nanoseconds : Nat
  deriving DecidableEq, Repr

def BootReading.difference {boot : Nat} (later earlier : BootReading boot) : Int :=
  (later.nanoseconds : Int) - (earlier.nanoseconds : Int)

/-- LocationManager snapshot with finite coordinates. Decode optional getters using their
corresponding `hasAltitude`, `hasAccuracy` and `hasVerticalAccuracy` results. -/
structure AndroidLocation (boot : Nat) where
  coordinate : Coordinate
  timeMillisSince1970 : Int
  elapsedRealtime : BootReading boot
  altitudeMeters : Option Rat := none
  accuracyMeters : Option Rat := none
  verticalAccuracyMeters : Option Rat := none

structure AndroidReport (boot : Nat) where
  reading : FixReport .androidLocation
  elapsedRealtime : BootReading boot

def AndroidLocation.project {boot : Nat} (value : AndroidLocation boot) : AndroidReport boot :=
  let fix := if value.coordinate.inRange then some {
    coordinate := value.coordinate
    datum := .unspecified
    heights := (value.altitudeMeters.map (fun meters => Height.mk meters .wgs84Ellipsoid)).toList
    horizontalAccuracy := Accuracy.ofEstimate? value.accuracyMeters .horizontalRadius68
    verticalAccuracy := if value.altitudeMeters.isSome then
      Accuracy.ofEstimate? value.verticalAccuracyMeters .verticalHalfInterval68 else none
  } else none
  ⟨⟨fix, some (EpochReading.ofTicks .androidLocation .millisecond value.timeMillisSince1970)⟩,
    value.elapsedRealtime⟩

/-- Finite CLLocation snapshot. Decode an invalid SDK coordinate as `none`.
The date field is the result of reading `timestamp.timeIntervalSince1970`. -/
structure CLLocation where
  coordinate : Option Coordinate
  altitudeMeters : Rat
  ellipsoidalAltitudeMeters : Rat
  horizontalAccuracyMeters : Rat
  verticalAccuracyMeters : Rat
  dateSecondsSince1970 : Rat

def CLLocation.fix? (value : CLLocation) : Option Fix := do
  let coordinate ← value.coordinate
  let horizontal ← Accuracy.ofEstimate? (some value.horizontalAccuracyMeters)
    .horizontalRadiusUnspecifiedConfidence
  guard coordinate.inRange
  let hasHeight := 0 < value.verticalAccuracyMeters
  return {
    coordinate
    datum := .wgs84
    heights := if hasHeight then
      [⟨value.altitudeMeters, .coreLocationMeanSeaLevel⟩,
       ⟨value.ellipsoidalAltitudeMeters, .wgs84Ellipsoid⟩] else []
    horizontalAccuracy := some horizontal
    verticalAccuracy := if hasHeight then
      some ⟨value.verticalAccuracyMeters, .verticalHalfIntervalApprox68⟩ else none
  }

def CLLocation.project (value : CLLocation) : FixReport .coreLocation :=
  ⟨value.fix?, some ⟨value.dateSecondsSince1970⟩⟩

end Silmaril.Science.GNSS.Platform
