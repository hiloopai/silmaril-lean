module

public import Silmaril.Languages.DateTime.Defs

/-! Go 1.24.0, linux/amd64, UTC views of time.Time. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Go

open Numeric.Timestamp Numeric.UnixRepresentation
open Numeric.Gregorian (yearStart)

/-- Go's internal second origin is 0001-01-01. The profile requires both
    the Unix and internal second counts to fit int64. -/
def unixToInternal : Int := -(yearStart 1 * 86400)

abbrev InRange (value : UnixNanos) : Prop :=
  let seconds := (Timespec.ofTicks value).seconds
  WordFormat.int64.InRange seconds ∧ WordFormat.int64.InRange (seconds + unixToInternal)

def Time := {value : UnixNanos // InRange value}

def Time.toTicks (value : Time) : UnixNanos := value.val

def Time.ofTicks? (value : UnixNanos) : Option Time :=
  if h : InRange value then some ⟨value, h⟩ else none

/-- `time.Unix(sec, nsec).UTC()`, including normalization of a signed nanosecond
    argument. None denotes inputs outside the admitted mathematical range. -/
def Time.unix (seconds nanos : Int64) : Option Time :=
  ofTicks? ⟨seconds.toInt * 1000000000 + nanos.toInt⟩

/-- `time.Date(..., time.UTC)` with signed 32-bit field inputs on linux/amd64.
    In-range field overflow is normalized, including month, day and subsecond carries. -/
def Time.dateUTC (year month day hour minute second nanos : Int32) : Option Time :=
  (normalizedUtc? year.toInt month.toInt day.toInt hour.toInt minute.toInt second.toInt
    nanos.toInt).bind ofTicks?

/-- The `Unix` family (seconds, millis, micros, nanos). A nonrepresentable count
    is outside the API contract. In particular UnixNano is undefined for the zero Time. -/
def Time.unixCount? (value : Time) (unit : TickUnit) : Option Int64 :=
  (WordFormat.int64.encode value.toTicks unit .floor).toOption

abbrev Duration := Int64

/-- Exact wall addition where Go's internal seconds retain the result. -/
def Time.add? (value : Time) (delta : Duration) : Option Time :=
  ofTicks? ⟨value.toTicks.ticks + delta.toInt⟩

def Duration.ofNanosSaturating (nanos : Int) : Duration :=
  if h : WordFormat.int64.InRange nanos then WordFormat.int64.ofInt nanos h
  else if nanos < WordFormat.int64.min then Int64.minValue else Int64.maxValue

def Time.sub (later earlier : Time) : Duration :=
  Duration.ofNanosSaturating (later.toTicks.ticks - earlier.toTicks.ticks)

/-- `time.Now` can carry an extra process-relative sample. UTC, serialization, and
    constructors operate on the wall value. The sample's identity is supplied by the caller. -/
structure Observation (origin : ClockOrigin) where
  wall : Time
  monotonic : Option (Sample .goMonotonic origin)

def Observation.stripMonotonic {origin : ClockOrigin} (value : Observation origin) :
    Observation origin := ⟨value.wall, none⟩

/-- `Time.Sub` uses monotonic readings if both are present, and wall time otherwise. -/
def Observation.sub {origin : ClockOrigin} (later earlier : Observation origin) : Duration :=
  match later.monotonic, earlier.monotonic with
  | some a, some b => Duration.ofNanosSaturating (a.difference b)
  | _, _ => later.wall.sub earlier.wall

inductive Layout where
  | rfc3339
  | rfc3339Nano
  | fixedMillis
  | percentDate
  deriving DecidableEq, Repr

inductive FormatResult where
  | utcSuffix (fraction : Option (Nat × Nat))
  | literal (text : String)
  deriving DecidableEq, Repr

/-- Observe the fractional digits before Z in the three selected UTC layouts,
    or the literal output of the percent-based pattern. Digits use a leading dot
    and implicit zero padding. Format is total for these layouts. -/
def Time.format (value : Time) (layout : Layout) : FormatResult :=
  let nanos := (Timespec.ofTicks value.toTicks).nanoseconds.val
  match layout with
  | .rfc3339 => .utcSuffix none
  | .fixedMillis => .utcSuffix (some (3, nanos / 1000000))
  | .rfc3339Nano =>
    let trimmed := (List.range 8).foldl
      (fun (digits, number) _ => if number % 10 = 0 then (digits - 1, number / 10)
        else (digits, number)) (9, nanos)
    .utcSuffix (if nanos = 0 then none else some trimmed)
  | .percentDate => .literal "%Y-%m-%d"

end Silmaril.Languages.DateTime.Go
