module

public import Silmaril.Numeric.UnixClock.Defs
public import Silmaril.Numeric.TimeZone.Defs

/-! # Civil and astronomical time coordinates

Exact relations use real-valued seconds on named axes. UTC uses Gregorian labels;
measured and realized scales use explicit data indexed by physical TAI instants.
-/

@[expose] public section

namespace Silmaril.Numeric.TimeScale

noncomputable section

inductive Scale where
  | tai
  | gps
  | gpsSystem
  | ttTAI
  | ttBIPM (edition : Nat)
  | ut1
  | utcLab (lab : String)

/-- Seconds measured from midnight on 1970-01-01 on the named scale, except
    both GPS coordinates count from the GPS epoch on 1980-01-06. -/
structure Reading (scale : Scale) where
  seconds : ℝ

abbrev TAI := Reading .tai
abbrev GPS := Reading .gps
abbrev TTTAI := Reading .ttTAI
abbrev UT1 := Reading .ut1

/-- TAI minus conventional GPS for calendar readings using the same origin. -/
def taiMinusGPS : ℝ := 19

/-- Conventional GPS epoch on the TAI axis, aligned to 1980-01-06 00:00:00 UTC.
    The nominal day count contributes 315964800 seconds and TAI minus UTC at
    that epoch contributes 19 seconds. IS-GPS-200N references UTC(USNO) for
    the system realization's epoch. -/
def gpsEpochTAI : TAI := ⟨315964800 + taiMinusGPS⟩

/-- Signed conventional GPS seconds from the GPS epoch. -/
def taiGPS : TAI ≃ GPS where
  toFun t := ⟨t.seconds - gpsEpochTAI.seconds⟩
  invFun g := ⟨g.seconds + gpsEpochTAI.seconds⟩
  left_inv := fun ⟨t⟩ => congrArg Reading.mk (sub_add_cancel t _)
  right_inv := fun ⟨g⟩ => congrArg Reading.mk (add_sub_cancel_right g _)

/-- The exact conventional atomic realization TT(TAI), in seconds. -/
def ttMinusTAI : ℝ := 32184 / 1000

def taiTTTAI : TAI ≃ TTTAI where
  toFun t := ⟨t.seconds + ttMinusTAI⟩
  invFun tt := ⟨tt.seconds - ttMinusTAI⟩
  left_inv := fun ⟨t⟩ => congrArg Reading.mk (add_sub_cancel_right t _)
  right_inv := fun ⟨tt⟩ => congrArg Reading.mk (sub_add_cancel tt _)

structure Source where
  identifier : String
  revision : String
  deriving DecidableEq

/-- Half-open support on the physical TAI axis. -/
structure Window where
  start : TAI
  stop : TAI
  ordered : start.seconds < stop.seconds

def Window.Contains (window : Window) (t : TAI) : Prop :=
  window.start.seconds ≤ t.seconds ∧ t.seconds < window.stop.seconds

instance (window : Window) (t : TAI) : Decidable (window.Contains t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Caller-supplied leap policy and support for step UTC. -/
structure UTCData where
  source : Source
  window : Window
  schedule : UnixClock.Schedule

namespace UTCData

def toTAI? (data : UTCData) (label : UnixClock.CivilLabel) : Option TAI := do
  let seconds ← data.schedule.toTAI? label
  let t : TAI := ⟨seconds⟩
  if data.window.Contains t then some t else none

def ofTAI? (data : UTCData) (t : TAI) : Option UnixClock.CivilLabel :=
  if data.window.Contains t then some (data.schedule.ofTAI t.seconds) else none

def taiMinusUTC? (data : UTCData) (t : TAI) : Option Int :=
  if data.window.Contains t then some (data.schedule.taiMinusUTC t.seconds) else none

/-- Interpret a normalized nominal Unix timestamp as an ordinary UTC label.
    This path carries no leap-second label. The schedule still checks deleted seconds. -/
def toTAIOfTicks? (data : UTCData) {unit : Timestamp.TickUnit}
    (stamp : Timestamp.Ticks .utcInstant unit) : Option TAI :=
  let civil := TimeZone.CivilReading.ofWall ⟨stamp.denote.ticks⟩
  data.toTAI? ⟨civil.date, (civil.nanosecondsOfDay : ℝ) / 1000000000⟩

/-- Normalize a tabulated UT1 minus UTC value (seconds) at its physical epoch.
    Use the resulting UT1 minus TAI values for interpolation across UTC steps. -/
def ut1MinusTAIOfUTC? (data : UTCData) (t : TAI) (ut1MinusUTC : ℝ) : Option ℝ :=
  (data.taiMinusUTC? t).map fun offset => ut1MinusUTC - (offset : ℝ)

end UTCData

/-- The sign, reference scale and, where relevant, realization of an offset. -/
inductive Correction where
  | gpsSystemMinusGPS
  | ut1MinusTAI
  | utcMinusUTCk (lab : String)
  | ttBIPMMinusTTTAI (edition : Nat)

inductive Estimate where
  | interpolated
  | predicted
  | modeled

inductive Origin where
  | publishedSample
  | estimate (method : Estimate)
  | broadcastDUT1

structure Sourced (α : Type) where
  value : α
  source : Source
  origin : Origin

def Sourced.map {α β : Type} (f : α → β) (x : Sourced α) : Sourced β :=
  ⟨f x.value, x.source, x.origin⟩

/-- Sample values in seconds keyed by exact TAI epoch, with an optional
    caller-supplied estimate. A published sample takes precedence at its epoch.
    Supply at most one sample per epoch (lookup takes the first match). -/
structure OffsetData (quantity : Correction) where
  source : Source
  window : Window
  samples : List (TAI × ℝ)
  estimate? : TAI → Option (Estimate × ℝ) := fun _ => none

def OffsetData.at? {quantity : Correction} (data : OffsetData quantity) (t : TAI) :
    Option (Sourced ℝ) :=
  if data.window.Contains t then
    match data.samples.find? (fun sample => decide (sample.1.seconds = t.seconds)) with
    | some (_, offset) => some ⟨offset, data.source, .publishedSample⟩
    | none => (data.estimate? t).map fun (method, offset) => ⟨offset, data.source, .estimate method⟩
  else none

/-- Apply the supplied GPS system minus conventional GPS correction, at or after the GPS epoch. -/
def gpsSystem? (data : OffsetData .gpsSystemMinusGPS) (t : TAI) :
    Option (Sourced (Reading .gpsSystem)) :=
  if gpsEpochTAI.seconds ≤ t.seconds then
    (data.at? t).map (Sourced.map fun offset => ⟨(taiGPS t).seconds + offset⟩)
  else none

/-- Apply the supplied edition's TT(BIPM) minus TT(TAI) correction. -/
def ttBIPM? {edition : Nat} (data : OffsetData (.ttBIPMMinusTTTAI edition)) (t : TAI) :
    Option (Sourced (Reading (.ttBIPM edition))) :=
  (data.at? t).map (Sourced.map fun offset => ⟨(taiTTTAI t).seconds + offset⟩)

abbrev EarthOrientation := OffsetData .ut1MinusTAI

def EarthOrientation.ut1? (data : EarthOrientation) (t : TAI) : Option (Sourced UT1) :=
  (data.at? t).map (Sourced.map fun offset => ⟨t.seconds + offset⟩)

/-- Recover UT1 minus UTC in seconds on the intersection of the two data supports. -/
def EarthOrientation.dut1? (data : EarthOrientation) (utc : UTCData) (t : TAI) :
    Option (Sourced ℝ) := do
  let taiMinusUTC ← utc.taiMinusUTC? t
  let offset ← data.at? t
  return offset.map fun seconds => seconds + (taiMinusUTC : ℝ)

/-- An announced Bulletin D correction UT1 minus UTC, in tenths of a second,
    used as a broadcast estimate over the supplied announcement interval. -/
structure BroadcastDUT1 where
  source : Source
  window : Window
  tenths : Int

def BroadcastDUT1.ut1? (dut1 : BroadcastDUT1) (utc : UTCData) (t : TAI) :
    Option (Sourced UT1) := do
  if dut1.window.Contains t then
    let offset ← utc.ut1MinusTAIOfUTC? t ((dut1.tenths : ℝ) / 10)
    return ⟨⟨t.seconds + offset⟩, dut1.source, .broadcastDUT1⟩
  else none

abbrev CircularT (lab : String) := OffsetData (.utcMinusUTCk lab)

/-- Subtract Circular T's UTC minus UTC(k) column (converted to seconds).
    This returns the laboratory reading on the nominal calendar coordinate;
    the TAI argument identifies the instant even during a UTC leap. -/
def CircularT.utcLab? {lab : String} (data : CircularT lab) (utc : UTCData) (t : TAI) :
    Option (Sourced (Reading (.utcLab lab))) := do
  let taiMinusUTC ← utc.taiMinusUTC? t
  let offset ← data.at? t
  return offset.map fun seconds => ⟨t.seconds - (taiMinusUTC : ℝ) - seconds⟩

end

end Silmaril.Numeric.TimeScale
