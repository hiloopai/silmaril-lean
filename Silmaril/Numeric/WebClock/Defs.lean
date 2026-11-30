module

public import Silmaril.Numeric.SystemClock.Defs
public import Silmaril.Numeric.UnixRepresentation.Binary64.Defs

/-! ECMA-262 (16th edition) wall time and High Resolution Time Level 3
(Working Draft of 6 November 2026), on an integer nanosecond input grid. -/

@[expose] public section

namespace Silmaril.Numeric.WebClock

open Timestamp UnixRepresentation Ieee754
open SystemClock (Resolution)

/-- Finite time values in the ECMAScript Date interval, in integral epoch milliseconds.
    The argument already describes the wall clock at the call. -/
def dateNow (wall : Ticks .utcInstant .millisecond) : Except Binary64.Error F64 :=
  if wall.ticks.natAbs ≤ 8640000000000000 then Binary64.encodeExact wall .millisecond
  else .error .overflow

/-- A single monotonic clock and estimated epoch shared by communicating contexts.
    A fresh execution or isolation group receives its own key. -/
structure SharedClock where
  execution : Nat
  group : Nat
  deriving DecidableEq, Repr

/-- A coordinate in nanoseconds on the group's monotonic axis. -/
structure Moment (clock : SharedClock) where
  nanos : Int

def minimumResolution (isolated : Bool) : Int :=
  if isolated then 5000 else 100000

/-- A deterministic implementation profile with fixed buckets. The bucket output
    can use a monotone implementation-selected mapping, including floor coarsening. -/
structure Coarsening (isolated : Bool) where
  grid : Resolution
  minimum : minimumResolution isolated ≤ grid.val
  bucketOutput : Int → Int
  nondecreasing : Monotone bucketOutput

def Coarsening.floor {isolated : Bool} (grid : Resolution)
    (minimum : minimumResolution isolated ≤ grid.val) : Coarsening isolated where
  grid := grid
  minimum := minimum
  bucketOutput bucket := bucket * grid.val
  nondecreasing _ _ h := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt grid.property)

def Coarsening.apply {isolated : Bool} (policy : Coarsening isolated) {clock : SharedClock}
    (time : Moment clock) : Moment clock :=
  ⟨policy.bucketOutput (time.nanos / policy.grid.val)⟩

/-- Calibrate the group's estimated monotonic epoch from the two unsafe readings,
    then coarsen using the default capability. -/
def estimateEpoch {clock : SharedClock} (policy : Coarsening false) (monotonic : Moment clock)
    (wall : Ticks .utcInstant .nanosecond) : Moment clock :=
  policy.apply ⟨monotonic.nanos - wall.ticks⟩

/-- An origin key denotes one initialization of one relevant global object.
    The origin and estimated epoch are already coarsened moments. -/
structure PerformanceContext where
  clock : SharedClock
  global : Nat
  timeOrigin : Moment clock
  estimatedEpoch : Moment clock
  isolated : Bool

inductive Basis where
  | origin (clock : SharedClock) (global : Nat) (zero : Int)
  | estimatedEpoch (clock : SharedClock) (zero : Int)
  deriving DecidableEq, Repr

structure PerformanceReading where
  basis : Basis
  nanos : Int
  deriving DecidableEq, Repr

/-- The exact duration before conversion to a DOMHighResTimeStamp. The basis
    includes its reference point, so inconsistent input contexts cannot compare. -/
def now (context : PerformanceContext) (policy : Coarsening context.isolated)
    (current : Moment context.clock) : PerformanceReading :=
  ⟨.origin context.clock context.global context.timeOrigin.nanos, (policy.apply current).nanos - context.timeOrigin.nanos⟩

/-- An epoch estimate on the shared monotonic clock, expressed as a duration. -/
def timeOrigin (context : PerformanceContext) : PerformanceReading :=
  ⟨.estimatedEpoch context.clock context.estimatedEpoch.nanos, context.timeOrigin.nanos - context.estimatedEpoch.nanos⟩

/-- Rebase a reading from this global object's origin onto its group's estimated
    epoch, before binary64 rounding. -/
def rebase? (context : PerformanceContext) (reading : PerformanceReading) :
    Option PerformanceReading :=
  if reading.basis = .origin context.clock context.global context.timeOrigin.nanos then
    some ⟨(timeOrigin context).basis, (timeOrigin context).nanos + reading.nanos⟩
  else none

def PerformanceReading.delta? (start finish : PerformanceReading) : Option Int :=
  if start.basis = finish.basis then some (finish.nanos - start.nanos) else none

/-- Convert a duration to finite binary64 milliseconds. The ticks only supply
    the scale for the shared encoder. The reading retains its own basis. -/
def PerformanceReading.toMilliseconds (reading : PerformanceReading) : Except Binary64.Error F64 :=
  Binary64.encodeRne (⟨reading.nanos⟩ : Ticks .utcInstant .nanosecond) .millisecond

end Silmaril.Numeric.WebClock
