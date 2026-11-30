module

public import Silmaril.Languages.DateTime.Defs
public import Silmaril.Numeric.UnixRepresentation.Binary64.Defs

/-! POSIX.1-2024 time.h surfaces on glibc 2.39, Linux x86-64 LP64. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.CPosix

open Numeric.Timestamp Numeric.UnixRepresentation Numeric.Ieee754
open Numeric.Gregorian (yearStart)

abbrev TimeT := Int64

/-- Inputs named as in `struct tm`. The UTC profile uses `tm_isdst ≤ 0` and
    disregards the input weekday and day of year. -/
structure TmInput where
  tmYear : Int32
  tmMon : Int32
  tmMday : Int32
  tmHour : Int32
  tmMin : Int32
  tmSec : Int32
  deriving DecidableEq, Repr

/-- The modeled fields of `struct tm`, with normalized civil fields in Gregorian coordinates.
    Weekday is Sunday-based, day of year is zero-based, and DST is always false. -/
structure BrokenDown where
  civil : CivilTime
  tmWday : Nat
  tmYday : Nat
  deriving DecidableEq, Repr

inductive ConversionFailure where
  | eoverflow
  deriving DecidableEq, Repr

/-- `gmtime_r` on the uniform Unix calendar. The failure is null with EOVERFLOW. -/
def gmtimeR (seconds : TimeT) : Except ConversionFailure BrokenDown :=
  let civil := CivilTime.ofTicks (Ticks.ofInt64 .utcInstant .second seconds)
  let day := seconds.toInt / 86400
  if WordFormat.int32.InRange (civil.date.year - 1900) then
    .ok ⟨civil, ((day + 4) % 7).toNat, (day - yearStart civil.date.year).toNat⟩
  else .error .eoverflow

/-- `localtime_r` when the timezone is configured as `TZ=UTC0`. -/
abbrev localtimeRUtc := gmtimeR

/-- `mktime` under `TZ=UTC0`, or GNU `timegm` with the same inputs. The success includes
    the updated fields. An epoch payload of −1 can be successful even though the C API
    also returns −1 on EOVERFLOW. -/
def mktimeUtc (input : TmInput) : Except ConversionFailure (TimeT × BrokenDown) := do
  let some ticks :=
    normalizedUtc? (input.tmYear.toInt + 1900) (input.tmMon.toInt + 1) input.tmMday.toInt
      input.tmHour.toInt input.tmMin.toInt input.tmSec.toInt 0
    | .error .eoverflow
  let .ok seconds := ticks.toInt64 .second | .error .eoverflow
  let fields ← gmtimeR seconds
  return (seconds, fields)

/-- `difftime` after exact difference of the two integral seconds, in the default
    nearest-even FP environment. The x86-64 long double intermediate holds the full difference. -/
def difftime (later earlier : TimeT) : F64 :=
  F64.ofBits (RationalRounding.roundRational ((later.toInt - earlier.toInt : Int) : ℚ))

inductive Format where
  | dateAndTime
  | percentF
  | empty
  deriving DecidableEq, Repr

inductive FormatResult where
  | written (bytes : Nat)
  | zero
  | outsideProfile
  deriving DecidableEq, Repr

/-- Observe the byte count of selected glibc `strftime` calls on normalized UTC data,
    in the C locale, with capacity including the terminating NUL. The selected date
    and time pattern is `%F %T`, with year 1000–9999. glibc copies the unknown `%f`
    literally. A zero return alone cannot distinguish empty output from insufficient capacity. -/
def strftime (value : BrokenDown) (format : Format) (capacity : Nat) : FormatResult :=
  let bytes := match format with
    | .dateAndTime => 19
    | .percentF => 2
    | .empty => 0
  if format = .dateAndTime ∧ (value.civil.date.year < 1000 ∨ 9999 < value.civil.date.year) then
    .outsideProfile
  else if bytes = 0 ∨ capacity ≤ bytes then .zero
  else .written bytes

end Silmaril.Languages.DateTime.CPosix
