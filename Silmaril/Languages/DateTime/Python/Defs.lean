module

public import Silmaril.Languages.DateTime.Defs
public import Silmaril.Numeric.UnixRepresentation.Binary64.Defs

/-! CPython 3.13.0 on Linux x86-64 with glibc 2.39, built-in datetime in UTC. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Python

open Numeric.Timestamp Numeric.UnixRepresentation Numeric.Ieee754
open Numeric.Gregorian (yearStart)

abbrev EpochMicros := Ticks .utcInstant .microsecond

abbrev InRange (value : EpochMicros) : Prop :=
  yearStart 1 * 86400000000 ≤ value.ticks ∧ value.ticks < yearStart 10000 * 86400000000

def UtcDateTime := {value : EpochMicros // InRange value}

inductive Error where
  | valueError
  | overflowError
  | osErrorOverflow
  | outsideProfile
  deriving DecidableEq, Repr

def UtcDateTime.toMicros (value : UtcDateTime) : EpochMicros := value.val

def UtcDateTime.ofMicros (value : EpochMicros) : Except Error UtcDateTime :=
  if h : InRange value then .ok ⟨value, h⟩ else .error .valueError

/-- Construct an aware UTC datetime from fields at Python's microsecond resolution. -/
def UtcDateTime.fromCivil (civil : CivilTime) : Except Error UtcDateTime :=
  match (civil.toTicks? .utcInstant).bind (·.rescale .microsecond) with
  | none => .error .valueError
  | some micros => ofMicros micros

namespace Internal

def fromRoundedMicros (micros : Int) : Except Error UtcDateTime :=
  let seconds := micros / 1000000
  let year := (CivilTime.ofTicks (⟨micros⟩ : EpochMicros)).date.year
  if ¬ WordFormat.int64.InRange seconds then .error .overflowError
  else if ¬ WordFormat.int32.InRange (year - 1900) then .error .osErrorOverflow
  else if ¬ WordFormat.int32.InRange year then .error .outsideProfile
  else UtcDateTime.ofMicros ⟨micros⟩

def roundHalfEven (q : ℚ) : Int :=
  let lower := ⌊q⌋
  let frac := q - (lower : ℚ)
  if frac < 1 / 2 ∨ (frac = 1 / 2 ∧ lower % 2 = 0) then lower else lower + 1

end Internal

/-- Integer argument to the UTC branch of `datetime.fromtimestamp`. -/
def UtcDateTime.fromTimestampInt (seconds : Int) : Except Error UtcDateTime :=
  Internal.fromRoundedMicros (seconds * 1000000)

/-- The float branch splits the finite binary64 value by truncation, multiplies
    the fraction by 10^6 in binary64, then rounds to an even microsecond at ties.
    The scoped libc path models the uniform-day UTC conversion. -/
def UtcDateTime.fromTimestampFloat (seconds : F64) : Except Error UtcDateTime := do
  let some q := Binary64.decodeCount? seconds .second .second
    | if seconds.IsNaN then .error .valueError
      else .error .overflowError
  let whole := if q < 0 then ⌈q⌉ else ⌊q⌋
  let fraction := (q - (whole : ℚ)) * 1000000
  let product := F64.ofBits (RationalRounding.roundRational fraction)
  let some rounded := product.toRat? | .error .overflowError
  Internal.fromRoundedMicros (whole * 1000000 + Internal.roundHalfEven rounded)

/-- For an aware UTC datetime this is timedelta.total_seconds, one nearest-even
    binary64 rounding of the exact elapsed microseconds divided by one million. -/
def UtcDateTime.timestamp (value : UtcDateTime) : F64 :=
  F64.ofBits (RationalRounding.roundRational (Binary64.count value.toMicros .second))

/-- Denotation of a normalized timedelta with integer arguments. The days field is
    limited to ±999999999. It uses floor normalization for negative values. -/
def Timedelta :=
  {us : Int // -999999999 * 86400000000 ≤ us ∧ us < 1000000000 * 86400000000}

def Timedelta.fromParts (days seconds micros : Int) : Except Error Timedelta :=
  let us := (days * 86400 + seconds) * 1000000 + micros
  if h : -999999999 * 86400000000 ≤ us ∧ us < 1000000000 * 86400000000 then .ok ⟨us, h⟩
  else .error .overflowError

def UtcDateTime.add (value : UtcDateTime) (delta : Timedelta) : Except Error UtcDateTime :=
  let ticks : EpochMicros := ⟨value.toMicros.ticks + delta.val⟩
  if h : InRange ticks then .ok ⟨ticks, h⟩ else .error .overflowError

abbrev MonotonicSample (origin : ClockOrigin) := Sample .pythonMonotonic origin

/-- Difference of `monotonic_ns` or `perf_counter_ns` readings on the pinned clock. -/
def elapsedNs {origin : ClockOrigin} (later earlier : MonotonicSample origin) : Int :=
  later.difference earlier

inductive Strftime where
  | percentF
  | delegated
  deriving DecidableEq, Repr

inductive StrftimeResult where
  | sixDigits (microseconds : Nat)
  | platformLocaleDependent
  deriving DecidableEq, Repr

/-- datetime implements `%f` locally. Delegated directives use time.strftime and its
    platform and locale behavior. -/
def UtcDateTime.strftime (value : UtcDateTime) : Strftime → StrftimeResult
  | .percentF => .sixDigits (value.toMicros.ticks % 1000000).toNat
  | .delegated => .platformLocaleDependent

inductive TimespecOption where
  | auto
  | seconds
  | milliseconds
  | microseconds
  | invalid
  deriving DecidableEq, Repr

/-- The `isoformat` fractional observation gives digit count and value, with a
    leading dot when present. Milliseconds truncate. Other parts of the text are omitted. -/
def UtcDateTime.isoformatFraction (value : UtcDateTime) (option : TimespecOption) :
    Except Error (Option (Nat × Nat)) :=
  let micros := (value.toMicros.ticks % 1000000).toNat
  match option with
  | .auto => .ok (if micros = 0 then none else some (6, micros))
  | .seconds => .ok none
  | .milliseconds => .ok (some (3, micros / 1000))
  | .microseconds => .ok (some (6, micros))
  | .invalid => .error .valueError

end Silmaril.Languages.DateTime.Python
