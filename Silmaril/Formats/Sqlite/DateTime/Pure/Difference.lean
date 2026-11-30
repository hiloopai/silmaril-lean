module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Format
public import Silmaril.Formats.Sqlite.DateTime.Pure.Modifier

/-! Calendar displacement used by SQLite 3.54.1's `timediff`. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Numeric.Gregorian (CivilDate)

structure Difference where
  negative : Bool
  years : Int
  months : Int
  remainingMillis : IJD
  deriving DecidableEq, Repr

/-- The signed displacement after the calendar part has been applied. -/
@[expose] def Difference.signedResidual (d : Difference) : IJD :=
  if d.negative then -d.remainingMillis else d.remainingMillis

/-- Record the remaining grid displacement from the chosen calendar anchor. -/
@[expose] def Difference.fromAnchor (negative : Bool) (years months : Int)
    (target anchor : IJD) : Difference :=
  ⟨negative, years, months, if negative then anchor - target else target - anchor⟩

private def retarget (state : DateState) (date : CivilDate) : DateState :=
  ({ state with iJD := none, ymd := some date } : DateState).computeJD

private structure Alignment where
  years : Int
  months : Int
  base : DateState

private def alignedMonths (target source : CivilDate) (direction : Int) : Int × Int :=
  let years := direction * (target.year - source.year)
  let months := direction * ((target.month : Int) - source.month)
  if months < 0 then (years - 1, months + 12) else (years, months)

private def align (negative : Bool) (target : IJD) (start : Alignment) : Option Alignment := do
  let direction : Int := if negative then -1 else 1
  let mut next := start
  -- Start in the target's month. A forward alignment can overshoot even
  -- after one retreat (for example, February 31 against March 1).
  -- A spill is at most three days, so a second retreat crosses the target.
  for _ in [:3] do
    let jd ← next.base.iJD
    if (if negative then jd ≥ target else jd ≤ target) then return next
    let date ← next.base.ymd
    next := {
      years := next.years - (if next.months == 0 then 1 else 0)
      months := if next.months == 0 then 11 else next.months - 1
      base := retarget next.base (shiftCivilMonth date 0 (-direction)) }
  none

/-- Compute SQLite's directional calendar displacement from source to
target. Inputs are the two independently finished single-argument states. -/
def difference (target source : DateState) : Option Difference := do
  let target := target.computeYMD_HMS
  let source := source.computeYMD_HMS
  let a ← target.iJD
  let b ← source.iJD
  let targetDate ← target.ymd
  let sourceDate ← source.ymd
  let negative := a < b
  let direction : Int := if negative then -1 else 1
  let (years, months) := alignedMonths targetDate sourceDate direction
  let base := if targetDate.year == sourceDate.year && targetDate.month == sourceDate.month then
      source
    else retarget source { sourceDate with year := targetDate.year, month := targetDate.month }
  let alignment ← align negative a ⟨years, months, base⟩
  let base ← alignment.base.iJD
  return .fromAnchor negative alignment.years alignment.months a base

/-- The source renders the residual by treating it as an offset from the
fixed Julian instant for 0000-01-01. -/
def formatDifference (d : Difference) : Option String := do
  let fields := ({ iJD := some (148699540800000 + d.remainingMillis) } : DateState).computeYMD_HMS
  let date ← fields.ymd
  let hms ← fields.hms
  return (if d.negative then "-" else "+") ++
    padInt 4 d.years ++ "-" ++ padInt 2 d.months ++ "-" ++ padInt 2 ((date.day : Int) - 1) ++
    " " ++ padInt 2 hms.hour ++ ":" ++ padInt 2 hms.minute ++ ":" ++
    (Number.fixed3WithReserve hms.seconds 6).1

def outputDifference (limits : Limits) (target source : DateState) : EvalResult :=
  match (difference target source).bind formatDifference with
  | some text => textResult limits text.toUTF8
  | none => .unsupported (.function .timediff)

end Silmaril.Formats.Sqlite.DateTime.Pure
