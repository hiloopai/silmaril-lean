module

public import Silmaril.Languages.DateTime.Defs

/-! Chrono 0.4.40, `DateTime<Utc>` on ordinary (non-leap) UTC fields. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Chrono

open Numeric.Timestamp Numeric.UnixRepresentation
open Numeric.Gregorian (yearStart)

/-- The ordinary UTC interval is half-open, using Chrono's packed date limits. -/
abbrev InRange (value : UnixNanos) : Prop :=
  yearStart (-262143) * 86400000000000 ≤ value.ticks ∧
    value.ticks < yearStart 262143 * 86400000000000

def UtcDateTime := {value : UnixNanos // InRange value}

def UtcDateTime.toTicks (value : UtcDateTime) : UnixNanos := value.val

def UtcDateTime.ofTicks? (value : UnixNanos) : Option UtcDateTime :=
  if h : InRange value then some ⟨value, h⟩ else none

/-- Scoped `from_timestamp`. Inputs with nanos ≥ 10^9 are outside the ordinary-second
    profile, even where Chrono accepts them as leap labels. -/
def UtcDateTime.fromTimestamp (seconds : Int64) (nanos : Fin 1000000000) : Option UtcDateTime :=
  ofTicks? ((⟨seconds.toInt, nanos⟩ : Timespec .utcInstant).toTicks)

def UtcDateTime.timestamp (value : UtcDateTime) : Int :=
  (Timespec.ofTicks value.toTicks).seconds

def UtcDateTime.timestampSubsecNanos (value : UtcDateTime) : Fin 1000000000 :=
  (Timespec.ofTicks value.toTicks).nanoseconds

def UtcDateTime.timestampNanosOpt (value : UtcDateTime) : Option Int64 :=
  (value.toTicks.toInt64 .nanosecond).toOption

/-- An exact nanosecond denotation of an admitted Chrono `TimeDelta`. -/
def TimeDelta := {ns : Int // ns.natAbs ≤ 9223372036854775807000000}

def UtcDateTime.checkedAddSigned (value : UtcDateTime) (delta : TimeDelta) : Option UtcDateTime :=
  ofTicks? ⟨value.toTicks.ticks + delta.val⟩

inductive Format where
  | percentF
  | dotF
  | dotThreeF
  | invalid
  deriving DecidableEq, Repr

inductive FormatError where
  | fmtError
  deriving DecidableEq, Repr

/-- Observe the optional dot, decimal digit count and unsigned displayed integer, in that order.
    Leading zeros are implicit. Use ordinary `format`, with Chrono's default decimal point.
    Invalid items fail at Display time. -/
def UtcDateTime.formatFraction (value : UtcDateTime) (format : Format) :
    Except FormatError (Option (Bool × Nat × Nat)) :=
  let nanos := value.timestampSubsecNanos.val
  match format with
  | .percentF => .ok (some (false, 9, nanos))
  | .dotThreeF => .ok (some (true, 3, nanos / 1000000))
  | .dotF =>
    if nanos = 0 then .ok none
    else if nanos % 1000000 = 0 then .ok (some (true, 3, nanos / 1000000))
    else if nanos % 1000 = 0 then .ok (some (true, 6, nanos / 1000))
    else .ok (some (true, 9, nanos))
  | .invalid => .error .fmtError

end Silmaril.Languages.DateTime.Chrono
