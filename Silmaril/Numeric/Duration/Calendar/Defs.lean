module

public import Silmaril.Numeric.TimeZone.Defs
public import Std.Time.Date.PlainDate

/-! # Calendar-relative durations on Gregorian wall readings -/

@[expose] public section

namespace Silmaril.Numeric.Duration.Calendar

open Gregorian TimeZone

/-- Apply signed calendar months first, then signed civil days. -/
structure Delta where
  months : Int
  days : Int
  deriving DecidableEq, Repr

inductive MonthEnd where
  | clip
  | reject
  deriving DecidableEq, Repr

structure Policy where
  monthEnd : MonthEnd
  resolve : ResolvePolicy

/-- Shift a valid Gregorian date using the standard date API's month addition.
    Reject mode requires the original day of month to survive the shift. -/
def Internal.shiftDate? (date : CivilDate) (months : Int) (policy : MonthEnd) : Option CivilDate := do
  let month ← Std.Time.Internal.Bounded.LE.ofInt date.month
  let day ← Std.Time.Internal.Bounded.LE.ofInt date.day
  let date ← Std.Time.PlainDate.ofYearMonthDay? (.ofInt date.year) month day
  let shifted := date.addMonthsClip (.ofInt months)
  if policy = .reject ∧ shifted.day ≠ date.day then none
  else some ⟨shifted.year.toInt, shifted.month.toNat, shifted.day.toNat⟩

/-- Month shifting retains the time of day. Days then advance on the uniform wall coordinate. -/
def Delta.shiftWall? (duration : Delta) (policy : MonthEnd) (wall : WallTime) : Option WallTime := do
  let monthWall ←
    if duration.months = 0 then some wall
    else do
      let civil := CivilReading.ofWall wall
      let date ← Internal.shiftDate? civil.date duration.months policy
      (⟨date, civil.nanosecondsOfDay⟩ : CivilReading).toWall?
  return ⟨monthWall.ticks + duration.days * nanosecondsPerDay⟩

/-- Use the supplied rules at both endpoints. Unsupported anchors, rejected dates,
    and targets without a supported preimage fail. The resolver controls folds. -/
def Delta.apply? (duration : Delta) (rules : Rules) (policy : Policy)
    (anchor : UnixTime) : Option UnixTime := do
  let wall ← rules.toLocal? anchor
  let target ← duration.shiftWall? policy.monthEnd wall
  rules.resolve? target policy.resolve

end Silmaril.Numeric.Duration.Calendar
