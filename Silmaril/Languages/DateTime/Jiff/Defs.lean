module

public import Silmaril.Languages.DateTime.Defs

/-! Jiff 0.2.1, epoch-relative timestamps and fixed signed durations. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Jiff

open Numeric.Timestamp Numeric.UnixRepresentation

/-- Jiff reserves room for all offsets up to 25h59m59s in magnitude. -/
def minSecond : Int := -377705116800 + 93599
def maxSecond : Int := 253402300799 - 93599

abbrev InRange (value : UnixNanos) : Prop :=
  minSecond * 1000000000 ≤ value.ticks ∧ value.ticks < (maxSecond + 1) * 1000000000

def Timestamp := {value : UnixNanos // InRange value}

inductive Error where
  | range
  deriving DecidableEq, Repr

def Timestamp.toTicks (value : Timestamp) : UnixNanos := value.val

/-- `from_nanosecond(i128)`. Mathematical inputs outside i128 also fail the narrower bound. -/
def Timestamp.fromNanosecond (nanos : Int) : Except Error Timestamp :=
  if h : InRange ⟨nanos⟩ then .ok ⟨⟨nanos⟩, h⟩ else .error .range

/-- `new(i64, i32)` checks the incoming seconds and signed fraction before normalization. -/
def Timestamp.new (seconds : Int64) (nanos : Int32) : Except Error Timestamp :=
  if minSecond ≤ seconds.toInt ∧ seconds.toInt ≤ maxSecond ∧ nanos.toInt.natAbs < 1000000000 then
    fromNanosecond (seconds.toInt * 1000000000 + nanos.toInt)
  else .error .range

def Timestamp.asSecond (value : Timestamp) : Int := value.toTicks.ticks.tdiv 1000000000

def Timestamp.asMillisecond (value : Timestamp) : Int := value.toTicks.ticks.tdiv 1000000

def Timestamp.subsecNanosecond (value : Timestamp) : Int := value.toTicks.ticks.tmod 1000000000

/-- Fixed `SignedDuration` with an i64 second field and a sign-aligned nanosecond field. -/
def SignedDuration :=
  {ns : Int // -9223372036854775808999999999 ≤ ns ∧ ns ≤ 9223372036854775807999999999}

def Timestamp.checkedAdd (value : Timestamp) (delta : SignedDuration) : Except Error Timestamp :=
  fromNanosecond (value.toTicks.ticks + delta.val)

inductive Format where
  | percentF
  | dotF
  | dotThreeF
  | invalid
  deriving DecidableEq, Repr

inductive FormatError where
  | strtimeError
  deriving DecidableEq, Repr

/-- Observe the optional dot, digit count and displayed unsigned integer for UTC
    `fmt::strtime::format`. Leading zeros are implicit.
    The fallible API reports a Jiff error. The Display convenience wrapper can panic. -/
def Timestamp.formatFraction (value : Timestamp) (format : Format) :
    Except FormatError (Option (Bool × Nat × Nat)) :=
  let nanos := (Timespec.ofTicks value.toTicks).nanoseconds.val
  let trimmed := (List.range 8).foldl
    (fun (digits, number) _ => if number % 10 = 0 then (digits - 1, number / 10)
      else (digits, number)) (9, nanos)
  match format with
  | .percentF => .ok (some (false, trimmed.1, trimmed.2))
  | .dotF => .ok (if nanos = 0 then none else some (true, trimmed.1, trimmed.2))
  | .dotThreeF => .ok (some (true, 3, nanos / 1000000))
  | .invalid => .error .strtimeError

end Silmaril.Languages.DateTime.Jiff
