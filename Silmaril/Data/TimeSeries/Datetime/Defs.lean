module

public import Silmaril.Data.TimeSeries.Defs
public import Silmaril.Data.TimeSeries.Grid.Defs
public import Silmaril.Data.TimeSeries.Operations.Defs
public import Silmaril.Data.TimeSeries.Sampling.Defs
public import Silmaril.Numeric.Duration.Fixed.Defs
public import Silmaril.Numeric.Gregorian.Defs
public import Silmaril.Numeric.Timestamp.Defs
public import Silmaril.Numeric.UnixRepresentation.Defs

/-! # Datetime-indexed series, fixed-duration tick schedules, and floor discretization

Builds directly on `Silmaril.Numeric.Timestamp`, `Silmaril.Numeric.Gregorian`,
`Silmaril.Numeric.UnixRepresentation`, `Silmaril.Numeric.Duration.Fixed`,
`Silmaril.Data.TimeSeries`, and `Silmaril.Data.TimeSeries.Grid`.

Coordinates stay indexed by `Timestamp.Kind`:
- `.utcInstant` counts nominal Unix ticks from 1970-01-01 00:00:00 UTC on uniform
  86,400-second days (no leap seconds; physical TAI/UTC requires `Numeric.UnixClock`).
- `.localReading` counts wall-clock ticks from local 1970-01-01 00:00:00 on uniform
  86,400-second days (no time-zone or DST adjustments; local-to-instant resolution
  requires `Numeric.TimeZone`).

`TickSchedule` represents fixed-duration uniform tick lattices (constant integer
multiples of a `TickUnit`), not variable-length calendar months/years or DST-adjusted
local days. Its integer tick indexing and Euclidean floor/bin discretization delegate
directly to `Grid.PosTickGrid ℤ` (`toUnitGrid`, `toNanoGrid`), alongside a matching
real-second `Grid.PosTickGrid ℝ` (`toSecondsGrid`).
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries.Datetime

open scoped NNReal
open Silmaril.Data.TimeSeries
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.UnixRepresentation (CivilTime TickRounding WordFormat)
open Silmaril.Numeric.Duration

/-! ## Checked `Fin`-indexed traversals -/

/-- Sequence a `Fin n`-indexed family of `Option` values in index order. -/
def traverseFinOption {α : Type*} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f =>
    match f 0 with
    | none => none
    | some head =>
      match traverseFinOption (fun i => f i.succ) with
      | none => none
      | some tail => some (Fin.cases head tail)

/-- Sequence a `Fin n`-indexed family of `Except` values in index order,
    returning the first error encountered. -/
def traverseFinExcept {ε α : Type*} : {n : Nat} → (Fin n → Except ε α) → Except ε (Fin n → α)
  | 0, _ => .ok Fin.elim0
  | _ + 1, f =>
    match f 0 with
    | .error e => .error e
    | .ok head =>
      match traverseFinExcept (fun i => f i.succ) with
      | .error e => .error e
      | .ok tail => .ok (Fin.cases head tail)

/-! ## Exact observation-time coordinates -/

/-- Exact signed integer epoch coordinate in nanoseconds on the timestamp's epoch scale. -/
def epochNanos {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) : Int :=
  t.denote.ticks

/-- Interpret a signed integer nanosecond epoch coordinate under an explicit `kind`. -/
def ofEpochNanos (kind : Kind) (nanos : Int) : Ticks kind .nanosecond :=
  ⟨nanos⟩

/-- Length of one payload tick in exact real seconds. -/
noncomputable def unitSeconds (unit : TickUnit) : ℝ :=
  (unit.nanosecondsPerTick : ℝ) / 1000000000

/-- Exact real-second epoch coordinate on the timestamp's epoch scale. -/
noncomputable def epochSeconds {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) : ℝ :=
  (t.denote.ticks : ℝ) / 1000000000

/-- Exact signed tick difference `stop - start` in a shared unit and epoch kind. -/
def tickDiff {kind : Kind} {unit : TickUnit} (start stop : Ticks kind unit) : Int :=
  stop.ticks - start.ticks

/-- Exact signed nanosecond difference `stop - start` on a shared epoch kind. -/
def nanoDiff {kind : Kind} {startUnit stopUnit : TickUnit}
    (start : Ticks kind startUnit) (stop : Ticks kind stopUnit) : Int :=
  stop.denote.ticks - start.denote.ticks

/-! ## Series coordinate maps and checked conversions -/

section SeriesMaps

variable {n : Nat} {kind : Kind} {unit source : TickUnit} {Value Ideal : Type*}

/-- Map a datetime series onto its signed integer epoch-nanosecond coordinate. -/
def toEpochNanos (s : Series n (Ticks kind unit) Value) : Series n Int Value :=
  s.mapTime epochNanos

/-- Lift a signed integer nanosecond series into `Ticks kind .nanosecond`. -/
def ofEpochNanosSeries (kind : Kind) (s : Series n Int Value) :
    Series n (Ticks kind .nanosecond) Value :=
  s.mapTime (ofEpochNanos kind)

/-- Normalize a datetime series to nanosecond ticks, preserving its epoch kind. -/
def toNanoseconds (s : Series n (Ticks kind unit) Value) :
    Series n (Ticks kind .nanosecond) Value :=
  s.mapTime Ticks.denote

/-- Map a datetime series onto exact real seconds for real-domain operations and candidates. -/
noncomputable def toEpochSeconds (s : Series n (Ticks kind unit) Value) : Series n ℝ Value :=
  s.mapTime epochSeconds

/-- Rescale every timestamp in a series exactly to `target`, failing if any timestamp
    is not an exact multiple of `target`. -/
def rescaleSeries? (target : TickUnit) (s : Series n (Ticks kind source) Value) :
    Option (Series n (Ticks kind target) Value) :=
  (traverseFinOption (fun i => (s.timestamps i).rescale target)).map
    (fun times => Series.ofColumns times s.values)

/-- Project every timestamp onto uniform-day Gregorian civil fields on the same epoch scale. -/
def toCivilTimes (s : Series n (Ticks kind unit) Value) : Series n CivilTime Value :=
  s.mapTime CivilTime.ofTicks

/-- Encode a civil-time series to nanosecond ticks on the caller-selected epoch `kind`,
    failing if any civil date or clock field is invalid. -/
def ofCivilTimes? (kind : Kind) (s : Series n CivilTime Value) :
    Option (Series n (Ticks kind .nanosecond) Value) :=
  (traverseFinOption (fun i => (s.timestamps i).toTicks? kind)).map
    (fun times => Series.ofColumns times s.values)

/-- Decode a series of fixed-width integer payloads using a caller-supplied kind and unit. -/
def ofWordTimestamps (format : WordFormat) (kind : Kind) (unit : TickUnit)
    (s : Series n format.Payload Value) : Series n (Ticks kind unit) Value :=
  s.mapTime (format.decode kind unit)

/-- Encode a datetime series into a bounded integer word format, reporting the first
    precision-loss or out-of-range error in index order. -/
def toWordTimestamps (format : WordFormat) (target : TickUnit)
    (rounding : TickRounding := .exact) (s : Series n (Ticks kind source) Value) :
    Except ConversionError (Series n format.Payload Value) :=
  (traverseFinExcept (fun i => format.encode (s.timestamps i) target rounding)).map
    (fun payloads => Series.ofColumns payloads s.values)

/-- Metric error model comparing ideal real seconds with decoded `epochSeconds`. -/
noncomputable def errorModel [PseudoMetricSpace Ideal] (decodeValue : Value → Ideal) :
    ErrorModel ℝ Ideal (Ticks kind unit) Value :=
  ErrorModel.ofDecode epochSeconds decodeValue

end SeriesMaps

/-! ## Uniform positive fixed-duration tick schedules -/

/-- A uniform positive fixed-duration tick lattice on a fixed epoch `kind` and `unit`.
    Index `k : Int` maps to `origin + k * step`, covering both positive and negative
    indices and pre-epoch times. -/
@[ext]
structure TickSchedule (kind : Kind) (unit : TickUnit) where
  origin : Ticks kind unit
  step : Int
  step_pos : 0 < step
  deriving DecidableEq

namespace TickSchedule

variable {kind : Kind} {unit source : TickUnit}

/-- Build a schedule directly from a positive `Duration.Fixed.Value` in the same unit. -/
def ofDuration (origin : Ticks kind unit) {repr : Fixed.Representation}
    (d : Fixed.Value (Fixed.Period.ofUnit unit) repr) (hpos : 0 < d.ticks) :
    TickSchedule kind unit :=
  ⟨origin, d.ticks, hpos⟩

/-- Build a schedule from any fixed rational duration that converts exactly to a
    strictly positive integer number of `unit` ticks. -/
def ofFixedDuration? (origin : Ticks kind unit) {period : Fixed.Period}
    {repr : Fixed.Representation} (d : Fixed.Value period repr) :
    Option (TickSchedule kind unit) :=
  match d.convert (Fixed.Period.ofUnit unit) (.unbounded .signed) .exact with
  | .ok converted =>
    if h : 0 < converted.ticks then some ⟨origin, converted.ticks, h⟩ else none
  | .error _ => none

/-- The canonical unit-step schedule anchored at the epoch zero (`0, 1, 2, ...`). -/
def epochUnit (kind : Kind) (unit : TickUnit) : TickSchedule kind unit :=
  ⟨⟨0⟩, 1, by decide⟩

/-- Uniform 86,400-second day schedule anchored at 1970-01-01 00:00:00 on the given epoch scale.
    Models uniform nominal/local days, not DST-adjusted local days or leap-second days. -/
def uniformDays (kind : Kind) : TickSchedule kind .second :=
  ⟨⟨0⟩, 86400, by decide⟩

/-- View the schedule step as a canonical nonnegative fixed duration. -/
def stepDuration (schedule : TickSchedule kind unit) :
    Fixed.Value (Fixed.Period.ofUnit unit) (.unbounded .nonnegative) :=
  ⟨schedule.step, ⟨fun _ => Int.le_of_lt schedule.step_pos, trivial⟩⟩

/-- Exact nanosecond width of one schedule step. -/
def stepNanos (schedule : TickSchedule kind unit) : Int :=
  schedule.step * unit.nanosecondsPerTick

theorem stepNanos_pos (schedule : TickSchedule kind unit) : 0 < schedule.stepNanos :=
  Int.mul_pos schedule.step_pos (by cases unit <;> decide)

/-- Exact real-second width of one schedule step. -/
noncomputable def stepSeconds (schedule : TickSchedule kind unit) : ℝ :=
  (schedule.stepNanos : ℝ) / 1000000000

theorem stepSeconds_pos (schedule : TickSchedule kind unit) : 0 < schedule.stepSeconds := by
  unfold stepSeconds
  have h : (0 : ℝ) < (schedule.stepNanos : ℝ) := Int.cast_pos.mpr schedule.stepNanos_pos
  positivity

/-- Nonnegative real-second error budget equal to one schedule step. -/
noncomputable def stepBudget (schedule : TickSchedule kind unit) : ℝ≥0 :=
  ⟨schedule.stepSeconds, schedule.stepSeconds_pos.le⟩

/-! ### Shared `Grid.PosTickGrid` views -/

/-- Underlying signed-integer tick grid in the schedule's native `unit`. -/
def toUnitGrid (schedule : TickSchedule kind unit) : Grid.PosTickGrid ℤ :=
  ⟨⟨schedule.origin.ticks, schedule.step⟩, schedule.step_pos⟩

/-- Underlying signed-integer epoch grid in exact nanoseconds. -/
def toNanoGrid (schedule : TickSchedule kind unit) : Grid.PosTickGrid ℤ :=
  ⟨⟨schedule.origin.denote.ticks, schedule.stepNanos⟩, schedule.stepNanos_pos⟩

/-- Underlying real-second tick grid matching `epochSeconds` and `stepSeconds`. -/
noncomputable def toSecondsGrid (schedule : TickSchedule kind unit) : Grid.PosTickGrid ℝ :=
  ⟨⟨epochSeconds schedule.origin, schedule.stepSeconds⟩, schedule.stepSeconds_pos⟩

/-- The tick at signed integer index `k : Int` on the schedule, delegated to `toUnitGrid.atInt`. -/
def atIndex (schedule : TickSchedule kind unit) (k : Int) : Ticks kind unit :=
  ⟨schedule.toUnitGrid.atInt k⟩

/-- Express the schedule at nanosecond precision, preserving all tick denotations. -/
def denote (schedule : TickSchedule kind unit) : TickSchedule kind .nanosecond :=
  ⟨schedule.origin.denote, schedule.stepNanos, schedule.stepNanos_pos⟩

/-- Finite dense regular timestamp grid, delegated to `toUnitGrid.schedule`. -/
def times (schedule : TickSchedule kind unit) (n : Nat) : Fin n → Ticks kind unit :=
  fun i => ⟨schedule.toUnitGrid.schedule n i⟩

/-- Sparse selection of schedule ticks at explicit signed integer indices,
    delegated to `toUnitGrid.selectInt`. -/
def select (schedule : TickSchedule kind unit) {n : Nat} (indices : Fin n → Int) :
    Fin n → Ticks kind unit :=
  fun i => ⟨schedule.toUnitGrid.selectInt indices i⟩

/-! ## Floor / bin discretization (delegated to `Grid.PosTickGrid ℤ`) -/

/-- Floor bin index using Euclidean division (toward `-∞`), delegated to `toUnitGrid.edivIndex`. -/
def binIndex (schedule : TickSchedule kind unit) (t : Ticks kind unit) : Int :=
  schedule.toUnitGrid.edivIndex t.ticks

/-- Nonnegative residual offset in `[0, step)`, delegated to `toUnitGrid.edivOffset`. -/
def binResidual (schedule : TickSchedule kind unit) (t : Ticks kind unit) : Int :=
  schedule.toUnitGrid.edivOffset t.ticks

/-- Left endpoint of the half-open bin containing `t`, delegated to `toUnitGrid.edivTime`. -/
def floorTick (schedule : TickSchedule kind unit) (t : Ticks kind unit) : Ticks kind unit :=
  ⟨schedule.toUnitGrid.edivTime t.ticks⟩

/-- Recover the unique signed schedule index if `t` lies exactly on the grid,
    delegated to `toUnitGrid.edivExactIndex?`. -/
def exactIndex? (schedule : TickSchedule kind unit) (t : Ticks kind unit) : Option Int :=
  schedule.toUnitGrid.edivExactIndex? t.ticks

/-- Cross-unit floor bin index computed in exact nanoseconds,
    delegated to `toNanoGrid.edivIndex`. -/
def binIndexOf (schedule : TickSchedule kind unit) (t : Ticks kind source) : Int :=
  schedule.toNanoGrid.edivIndex (epochNanos t)

/-- Nonnegative nanosecond residual in `[0, stepNanos)`,
    delegated to `toNanoGrid.edivOffset`. -/
def binResidualNanos (schedule : TickSchedule kind unit) (t : Ticks kind source) : Int :=
  schedule.toNanoGrid.edivOffset (epochNanos t)

/-- Cross-unit floor discretization to the containing bin's left endpoint in `unit`. -/
def floorTickOf (schedule : TickSchedule kind unit) (t : Ticks kind source) : Ticks kind unit :=
  schedule.atIndex (schedule.binIndexOf t)

/-- Cross-unit exact index lookup in nanosecond coordinates,
    delegated to `toNanoGrid.edivExactIndex?`. -/
def exactIndexOf? (schedule : TickSchedule kind unit) (t : Ticks kind source) : Option Int :=
  schedule.toNanoGrid.edivExactIndex? (epochNanos t)

/-! ## Bounded-word schedule and discretization checks -/

/-- Compute `schedule.atIndex k` in unbounded integers, then check `format.InRange`. -/
def atIndexBounded (schedule : TickSchedule kind unit) (format : WordFormat) (k : Int) :
    Except ConversionError format.Payload :=
  format.encode (schedule.atIndex k) unit .exact

/-- Generate a bounded-word finite schedule, returning `.error .outOfRange` if any tick
    falls outside `format`'s inclusive range. -/
def timesBounded (schedule : TickSchedule kind unit) (format : WordFormat) (n : Nat) :
    Except ConversionError (Fin n → format.Payload) :=
  traverseFinExcept (fun i : Fin n => schedule.atIndexBounded format i.val)

/-! ## Series constructors and discretization -/

variable {n : Nat} {Value : Type*}

/-- Build a dense regular series on `schedule` from its value column. -/
def ofSchedule (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    Series n (Ticks kind unit) Value :=
  Series.ofColumns (schedule.times n) values

/-- Build a sparse on-grid series on `schedule` from explicit signed tick indices and values. -/
def ofSparseSchedule (schedule : TickSchedule kind unit) (indices : Fin n → Int)
    (values : Fin n → Value) : Series n (Ticks kind unit) Value :=
  Series.ofColumns (schedule.select indices) values

/-- Discretize every observation's timestamp to the left endpoint of its containing bin. -/
def discretize (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value) :
    Series n (Ticks kind unit) Value :=
  s.mapTime schedule.floorTickOf

/-- Discretize every observation's timestamp to its signed integer bin index,
    delegated to `toNanoGrid.discretizeIntIndex`. -/
def discretizeBins (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value) :
    Series n Int Value :=
  schedule.toNanoGrid.discretizeIntIndex (toEpochNanos s)

/-- Require every observation to lie exactly on the schedule grid, returning `none` if any
    observation is off-grid. -/
def discretizeExact? (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) : Option (Series n (Ticks kind unit) Value) :=
  (traverseFinOption (fun i => schedule.exactIndexOf? (s.timestamps i))).map
    (fun indices => Series.ofColumns (schedule.select indices) s.values)

/-- Floor-discretize in unbounded integers and then check that every resulting bin timestamp
    fits in `format` (catching both positive overflow and negative floor underflow). -/
def discretizeWord (schedule : TickSchedule kind unit) (format : WordFormat)
    (s : Series n (Ticks kind source) Value) : Except ConversionError (Series n format.Payload Value) :=
  toWordTimestamps format unit .exact (schedule.discretize s)

end TickSchedule

end Silmaril.Data.TimeSeries.Datetime
