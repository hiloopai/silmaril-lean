module

public import Silmaril.Languages.DateTime.Defs

/-! C++20 chrono on GCC/libstdc++ 14.2.0, Linux x86-64 LP64. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Cpp

open Numeric.Timestamp Numeric.UnixRepresentation

/-- Integral chrono duration using the libstdc++ signed 64-bit rep and a selected period. -/
structure Duration (period : TickUnit) where
  count : Int64
  deriving DecidableEq, Repr

def Duration.ofCount? (period : TickUnit) (count : Int) : Option (Duration period) :=
  if h : WordFormat.int64.InRange count then some ⟨WordFormat.int64.ofInt count h⟩ else none

/-- `duration_cast` on the decimal integral periods, with representable arithmetic.
    Division truncates toward zero. None denotes an excluded out-of-range calculation. -/
def Duration.cast? {source : TickUnit} (value : Duration source) (target : TickUnit) :
    Option (Duration target) :=
  ofCount? target ((value.count.toInt * source.nanosecondsPerTick).tdiv target.nanosecondsPerTick)

structure SystemTime where
  count : Int64
  deriving DecidableEq, Repr

def SystemTime.epoch : SystemTime := ⟨0⟩

def SystemTime.toTicks (value : SystemTime) : UnixNanos :=
  Ticks.ofInt64 .utcInstant .nanosecond value.count

def SystemTime.ofTicks? (value : UnixNanos) : Option SystemTime :=
  (value.toInt64 .nanosecond).toOption.map SystemTime.mk

def SystemTime.checkedAdd (value : SystemTime) (delta : Duration .nanosecond) : Option SystemTime :=
  ofTicks? ⟨value.count.toInt + delta.count.toInt⟩

/-- libstdc++ uses `duration_cast<seconds>`, including for pre-epoch values. -/
def SystemTime.toTimeT (value : SystemTime) : Int64 :=
  Int64.ofInt (value.count.toInt.tdiv 1000000000)

/-- `from_time_t` in the range where the signed nanosecond multiplication is defined. -/
def SystemTime.fromTimeT? (seconds : Int64) : Option SystemTime :=
  ((⟨seconds⟩ : Duration .second).cast? .nanosecond).map (fun duration => ⟨duration.count⟩)

abbrev SteadyTime (origin : ClockOrigin) := Sample .cppSteady origin

/-- Difference where the pinned `steady_clock::duration` can represent it. -/
def SteadyTime.checkedDifference {origin : ClockOrigin} (later earlier : SteadyTime origin) :
    Option (Duration .nanosecond) :=
  Duration.ofCount? .nanosecond (later.difference earlier)

inductive Format where
  | seconds
  | invalid
  deriving DecidableEq, Repr

inductive FormatError where
  | formatError
  | outsideProfile
  deriving DecidableEq, Repr

/-- The selected locale contract for std::format. Without L the classic decimal point applies.
    With L the caller supplies the selected numpunct facet's decimal point. -/
inductive FormatLocale where
  | classic
  | localized (decimalPoint : Char)
  deriving DecidableEq, Repr

/-- Observe `%S` on a nanosecond `sys_time`, as seconds, decimal point, and exactly
    nine fractional digits. A malformed specifier is a format_error in runtime format
    checking, or a diagnostic if checked at compile time. The floored day must
    be representable in the nanosecond duration used by libstdc++'s subtraction. -/
def SystemTime.formatSeconds (value : SystemTime) (format : Format) (locale : FormatLocale) :
    Except FormatError (Nat × Char × Fin 1000000000) :=
  match format with
  | .invalid => .error .formatError
  | .seconds =>
    let split := Timespec.ofTicks value.toTicks
    let decimal := match locale with
      | .classic => '.'
      | .localized point => point
    if WordFormat.int64.InRange (split.seconds / 86400 * 86400000000000) then
      .ok ((split.seconds % 60).toNat, decimal, split.nanoseconds)
    else .error .outsideProfile

end Silmaril.Languages.DateTime.Cpp
