module

public import Silmaril.Numeric.UnixRepresentation.Defs

/-! Shared coordinates for the pinned language datetime profiles. -/

@[expose] public section

namespace Silmaril.Languages.DateTime

open Numeric.Timestamp
open Numeric.Gregorian (CivilDate)

abbrev UnixNanos := Ticks .utcInstant .nanosecond

/-- Identity supplied by the observation environment for one clock instance and origin.
    Equal identities are a promise that readings use the same coordinate. -/
structure ClockOrigin where
  private mk ::
  private instanceNumber : Nat

@[no_expose] def ClockOrigin.ofInstance (instanceNumber : Nat) : ClockOrigin := ⟨instanceNumber⟩

inductive ElapsedClock where
  | rustInstant
  | cppSteady
  | pythonMonotonic
  | goMonotonic

/-- An elapsed-clock sample indexed by its family and origin. The coordinate is private. -/
structure Sample (clock : ElapsedClock) (origin : ClockOrigin) where
  private mk ::
  private nanoseconds : Int

/-- Record an observation in the supplied origin's private coordinate. -/
@[no_expose] def Sample.record (clock : ElapsedClock) (origin : ClockOrigin) (nanoseconds : Int) :
    Sample clock origin := ⟨nanoseconds⟩

/-- Observations must refer to the same family and origin. -/
@[no_expose] def Sample.difference {clock : ElapsedClock} {origin : ClockOrigin}
    (later earlier : Sample clock origin) : Int :=
  later.nanoseconds - earlier.nanoseconds

theorem Sample.difference_record (clock : ElapsedClock) (origin : ClockOrigin) (a b : Int) :
    (Sample.record clock origin a).difference (Sample.record clock origin b) = a - b := by
  unfold Sample.difference Sample.record
  rfl

/-- Normalize an overflowing month and day, then carry the clock fields on uniform days.
    The initial arithmetic uses mathematical integers. Callers specify the native range. -/
def normalizedUtc? (year month day hour minute second nanosecond : Int) : Option UnixNanos := do
  let monthIndex := month - 1
  let first : CivilDate := ⟨year + monthIndex / 12, (monthIndex % 12).toNat + 1, 1⟩
  let start ← first.toEpochDay?
  return ⟨((start + day - 1) * 86400 + hour * 3600 + minute * 60 + second) *
    1000000000 + nanosecond⟩

end Silmaril.Languages.DateTime
