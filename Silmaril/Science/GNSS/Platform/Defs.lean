module

public import Silmaril.Science.GNSS.Fix.Defs
public import Silmaril.Numeric.Timestamp.Defs

/-! # Geodetic fixes and time readings from three location APIs

These are field-level snapshots of gpsd 3.25 libgps TPV reads, Android API 31
LocationManager locations, and iOS 17 CLLocation values. See
`docs/projects/numerics/gnss-platform-interfaces.md` for the decoding boundary.
-/

@[expose] public section

namespace Silmaril.Science.GNSS.Platform

open Numeric.Timestamp (TickUnit)
open GNSS.Fix (AdvertisedPositionAccuracy AdvertisedTimeAccuracy Available Confidence Extent
  PartialFix Referenced SpatialReference TimeReference)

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
  deriving DecidableEq, Repr

inductive HeightReference where
  | wgs84Ellipsoid
  | gpsdEllipsoid
  | gpsdMeanSeaLevel
  | coreLocationMeanSeaLevel
  deriving DecidableEq, Repr

abbrev Height := GNSS.Fix.Height HeightReference

structure PositionFields where
  coordinate : Coordinate
  heights : List Height
  horizontalAccuracy : Option AdvertisedPositionAccuracy
  verticalAccuracy : Option AdvertisedPositionAccuracy
  deriving DecidableEq, Repr

abbrev PositionRef := SpatialReference HorizontalDatum Unit
abbrev Fix := Referenced PositionFields PositionRef

inductive Source where
  | gpsd | androidLocation | coreLocation
  deriving DecidableEq, Repr

/-- An API's date reading relative to 1970-01-01, indexed by its source.
The index retains the interpretation even when two numeric readings agree. -/
structure EpochReading (source : Source) where
  secondsSince1970 : Rat
  deriving DecidableEq, Repr

inductive DateOrigin where
  | january1970UTC
  deriving DecidableEq, Repr

abbrev DateRef := TimeReference DateOrigin String Source
abbrev FixReport (source : Source) := PartialFix PositionFields PositionRef (EpochReading source) DateRef

/-- The date profile establishes the epoch label and reporting path. A
continuous scale and the realization by a physical clock need separate evidence. -/
def EpochReading.referenced {source : Source} (date : EpochReading source) :
    Referenced (EpochReading source) DateRef :=
  ⟨date, ⟨some .january1970UTC, none, source⟩⟩

/-- Change units while keeping the caller's source interpretation. -/
def EpochReading.ofTicks (source : Source) (unit : TickUnit) (ticks : Int) : EpochReading source :=
  ⟨mkRat (ticks * unit.nanosecondsPerTick) 1000000000⟩

/-- Retain an estimate when it is present and nonnegative. -/
def positionAccuracy? (value : Option Rat) (extent : Extent) (confidence : Confidence) :
    Option AdvertisedPositionAccuracy := do
  let meters ← value
  if 0 ≤ meters then some ⟨meters, extent, confidence⟩ else none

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

/-- Validate the representation of the TPV client's date field. -/
def GpsdFix.date (value : GpsdFix) : Available (EpochReading .gpsd) := do
  if !value.set.time || value.timeSeconds == 0 then throw .missing
  if value.timeNanosecond < 0 || 1000000000 ≤ value.timeNanosecond then throw .invalid
  return EpochReading.ofTicks .gpsd .nanosecond
    (value.timeSeconds * 1000000000 + value.timeNanosecond)

/-- The reported `ept` estimate in seconds, with unspecified confidence. -/
def GpsdFix.timeAccuracy? (value : GpsdFix) : Option AdvertisedTimeAccuracy := do
  let estimate ← value.ept
  if value.set.timeError && decide (0 ≤ estimate) then some ⟨estimate, .unspecified⟩ else none

def GpsdFix.position (value : GpsdFix) : Available Fix := do
  let mode ← Available.ofOption value.mode? .missing
  match mode with
  | .notSeen => throw .missing
  | .noFix => throw .noFix
  | .unrecognized _ => throw .unsupported
  | .fix2D | .fix3D => pure ()
  if !value.set.latLon then throw .missing
  let lat ← Available.ofOption value.latitude .missing
  let lon ← Available.ofOption value.longitude .missing
  let coordinate : Coordinate := ⟨lat, lon⟩
  if !coordinate.inRange then throw .invalid
  let heights := if mode == .fix3D && value.set.altitude then
    (value.altHAE.map (fun meters => GNSS.Fix.Height.mk meters .gpsdEllipsoid)).toList ++
    (value.altMSL.map (fun meters => GNSS.Fix.Height.mk meters .gpsdMeanSeaLevel)).toList
  else []
  let datum := if value.datum.isEmpty then none else some (.reported value.datum)
  return ⟨{
    coordinate
    heights
    horizontalAccuracy := positionAccuracy? value.eph .horizontalEstimate .unspecified
    verticalAccuracy := if !heights.isEmpty && value.set.verticalError then
      positionAccuracy? value.epv .verticalEstimate .unspecified else none
  }, ⟨datum, none⟩⟩

structure GpsdReport where
  reading : FixReport .gpsd
  mode : Option GpsdMode
  status : Option GpsdStatus
  timeAccuracy : Option AdvertisedTimeAccuracy

def GpsdFix.project (value : GpsdFix) : GpsdReport :=
  ⟨⟨value.position, value.date.map EpochReading.referenced⟩,
    value.mode?, value.status?, value.timeAccuracy?⟩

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

def AndroidLocation.position {boot : Nat} (value : AndroidLocation boot) : Available Fix := do
  if !value.coordinate.inRange then throw .invalid
  let confidence := Confidence.probability (68 / 100)
  return ⟨{
    coordinate := value.coordinate
    heights := (value.altitudeMeters.map fun meters =>
      GNSS.Fix.Height.mk meters .wgs84Ellipsoid).toList
    horizontalAccuracy := positionAccuracy? value.accuracyMeters .horizontalRadius confidence
    verticalAccuracy := if value.altitudeMeters.isSome then
      positionAccuracy? value.verticalAccuracyMeters .verticalHalfInterval confidence else none
  }, ⟨none, none⟩⟩

def AndroidLocation.project {boot : Nat} (value : AndroidLocation boot) : AndroidReport boot :=
  let date := EpochReading.ofTicks .androidLocation .millisecond value.timeMillisSince1970
  ⟨⟨value.position, .ok date.referenced⟩, value.elapsedRealtime⟩

/-- Finite CLLocation snapshot. Decode an invalid SDK coordinate as `none`.
The date field is the result of reading `timestamp.timeIntervalSince1970`. -/
structure CLLocation where
  coordinate : Option Coordinate
  altitudeMeters : Rat
  ellipsoidalAltitudeMeters : Rat
  horizontalAccuracyMeters : Rat
  verticalAccuracyMeters : Rat
  dateSecondsSince1970 : Rat

def CLLocation.position (value : CLLocation) : Available Fix := do
  let coordinate ← Available.ofOption value.coordinate .invalid
  if !coordinate.inRange then throw .invalid
  let horizontal ← Available.ofOption
    (positionAccuracy? (some value.horizontalAccuracyMeters) .horizontalRadius .unspecified)
    .invalid
  let hasHeight := 0 < value.verticalAccuracyMeters
  return ⟨{
    coordinate
    heights := if hasHeight then
      [⟨value.altitudeMeters, .coreLocationMeanSeaLevel⟩,
       ⟨value.ellipsoidalAltitudeMeters, .wgs84Ellipsoid⟩] else []
    horizontalAccuracy := some horizontal
    verticalAccuracy := if hasHeight then
      some ⟨value.verticalAccuracyMeters, .verticalHalfInterval, .approximateProbability (68 / 100)⟩
      else none
  }, ⟨some .wgs84, none⟩⟩

def CLLocation.project (value : CLLocation) : FixReport .coreLocation :=
  let date : EpochReading .coreLocation := ⟨value.dateSecondsSince1970⟩
  ⟨value.position, .ok date.referenced⟩

end Silmaril.Science.GNSS.Platform
