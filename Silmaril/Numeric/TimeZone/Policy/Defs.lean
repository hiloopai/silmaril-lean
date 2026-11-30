module

public import Silmaril.Numeric.TimeZone.Named.Defs

/-! # Dated base offsets and signed saving from a source policy -/

@[expose] public section

namespace Silmaril.Numeric.TimeZone

open Timestamp

/-- An explicit source decomposition in whole seconds. The base is the source's
    standard offset, and saving may be negative, zero or positive. -/
structure OffsetPolicy where
  baseSeconds : Int
  savingSeconds : Int
  deriving DecidableEq, Repr

def OffsetPolicy.totalSeconds (policy : OffsetPolicy) : Int :=
  policy.baseSeconds + policy.savingSeconds

/-- The new policy applies at `instant`, even when the effective offset is unchanged. -/
structure PolicyChange where
  instant : Ticks .utcInstant .second
  after : OffsetPolicy

def PolicyChange.toSecondTransition (change : PolicyChange) : SecondTransition :=
  ⟨change.instant, change.after.totalSeconds⟩

/-- A supplied source policy with strictly increasing cuts inside `[start, stop)`.
    The producer supplies every policy change within that scope. -/
structure PolicySchedule where
  name : String
  start : Ticks .utcInstant .second
  stop : Ticks .utcInstant .second
  initial : OffsetPolicy
  changes : List PolicyChange
  ordered : Schedule.Ordered start.denote stop.denote
    ((changes.map PolicyChange.toSecondTransition).map SecondTransition.toTransition)

namespace PolicySchedule

/-- Check the support and the ordering of the supplied cuts. -/
def ofChanges? (name : String) (start stop : Ticks .utcInstant .second)
    (initial : OffsetPolicy) (changes : List PolicyChange) : Option PolicySchedule :=
  if h : Schedule.Ordered start.denote stop.denote
      ((changes.map PolicyChange.toSecondTransition).map SecondTransition.toTransition) then
    some ⟨name, start, stop, initial, changes, h⟩
  else none

/-- Project to exact wall conversion and local resolution, retaining all cuts. -/
def namedZone (schedule : PolicySchedule) : NamedZone :=
  ⟨schedule.name, schedule.start, schedule.stop, schedule.initial.totalSeconds,
    schedule.changes.map PolicyChange.toSecondTransition, schedule.ordered⟩

namespace Internal

def policyAt? (start stop : UnixTime) (initial : OffsetPolicy) (instant : UnixTime) :
    List PolicyChange → Option OffsetPolicy
  | [] => if start.ticks ≤ instant.ticks ∧ instant.ticks < stop.ticks then some initial else none
  | change :: rest =>
    if start.ticks ≤ instant.ticks ∧ instant.ticks < change.instant.denote.ticks then some initial
    else policyAt? change.instant.denote stop change.after instant rest

end Internal

/-- The supplied policy at a nominal Unix instant, within the declared support. -/
def policyAt? (schedule : PolicySchedule) (instant : UnixTime) : Option OffsetPolicy :=
  Internal.policyAt? schedule.start.denote schedule.stop.denote schedule.initial instant schedule.changes

end PolicySchedule
end Silmaril.Numeric.TimeZone
