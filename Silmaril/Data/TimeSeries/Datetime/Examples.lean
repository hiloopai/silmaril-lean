module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Silmaril.Data.TimeSeries.Datetime.Thms
import Silmaril.Data.TimeSeries.Datetime.Interop.Thms
import Silmaril.Data.TimeSeries.Grid.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.TimeZone.Thms
meta import Silmaril.Data.TimeSeries.Datetime.Defs
meta import Silmaril.Data.TimeSeries.Datetime.Interop.Defs
meta import Silmaril.Formats.DatetimeInterop.Defs
meta import Silmaril.Numeric.Gregorian.Defs
meta import Silmaril.Numeric.UnixRepresentation.Defs

/-! # Checked examples for datetime regular, sparse, irregular series and floor discretization

Covers:
1. Exact `epochNanos`, `ofEpochNanos`, `epochSeconds`, and uniform-day civil conversions across
   negative and positive epoch times.
2. Uniform positive fixed-duration `TickSchedule` (including `Duration.Fixed` construction),
   dense regular vs sparse on-grid selection vs arbitrary irregular timestamps, and thin
   bridges to `Operations.uniformTimes`, `forwardSlope?`, and `interpolateGrid?`.
3. Safe floor/bin discretization on negative epoch times, cross-unit discretization, uniform-day
   alignment with `Gregorian.CivilDate`, and `TimeSeries.candidates` + Lipschitz value error.
4. Bounded-word overflow checks: Year-2038 `Int32` schedule overflow, `Int64.minValue` floor
   discretization underflow, and `UInt64` negative-epoch rejection.
5. Boundary contrasts: `.utcInstant` vs `.localReading`, DST fold via `Numeric.TimeZone`,
   variable-length calendar months vs fixed durations, and `Formats.DatetimeInterop` roundtrip.
-/

namespace Silmaril.Data.TimeSeries.Datetime.Examples

open scoped NNReal
open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.UnixRepresentation (CivilTime WordFormat)
open Silmaril.Numeric.Duration
open Silmaril.Numeric.TimeZone (Offset Schedule Transition)

/-! ## 1. Exact coordinates across negative and positive epoch times -/

private def halfSecondBeforeEpoch : Ticks .utcInstant .millisecond := ⟨-500⟩
private def halfSecondSchedule : TickSchedule .utcInstant .millisecond :=
  ⟨halfSecondBeforeEpoch, 500, by decide⟩

private def halfSecondDuration :
    Fixed.Value (Fixed.Period.ofUnit .millisecond) (.unbounded .nonnegative) :=
  ⟨500, ⟨fun _ => by decide, trivial⟩⟩

example : epochNanos halfSecondBeforeEpoch = -500000000 := rfl

example : ofEpochNanos .utcInstant (epochNanos halfSecondBeforeEpoch) =
    halfSecondBeforeEpoch.denote := rfl

example : epochSeconds halfSecondBeforeEpoch = (-1 : ℝ) / 2 := by
  norm_num [epochSeconds, halfSecondBeforeEpoch, Ticks.denote, TickUnit.nanosecondsPerTick]

#guard CivilTime.ofTicks halfSecondBeforeEpoch =
  ⟨⟨1969, 12, 31⟩, 23, 59, 59, ⟨500000000, by decide⟩⟩

example : TickSchedule.ofFixedDuration? halfSecondBeforeEpoch halfSecondDuration =
    some halfSecondSchedule := by
  decide

/-! ## 2. Dense regular vs sparse selection vs irregular explicit timestamps -/

private def regularSeries : Series 3 (Ticks .utcInstant .millisecond) ℝ :=
  halfSecondSchedule.ofSchedule ![0, 1, 2]

example : Operations.forwardSlope? (toEpochSeconds regularSeries).timestamps
    regularSeries.values 0 = some (2 : ℝ) := by
  change Operations.forwardSlope?
      (toEpochSeconds (halfSecondSchedule.ofSchedule (![0, 1, 2] : Fin 3 → ℝ))).timestamps
      (![0, 1, 2] : Fin 3 → ℝ) 0 = some 2
  rw [TickSchedule.forwardSlope?_ofSchedule]
  norm_num [halfSecondSchedule, TickSchedule.stepSeconds, TickSchedule.stepNanos,
    TickUnit.nanosecondsPerTick, Operations.forwardDiff, Operations.segmentLeft,
    Operations.segmentRight]

/-- A sparse on-grid series on the same 500 ms schedule skipping index 1 (gap = 1000 ms). -/
private def sparseIndices : Fin 3 → Int := ![0, 2, 3]

private def sparseSeries : Series 3 (Ticks .utcInstant .millisecond) ℝ :=
  halfSecondSchedule.ofSparseSchedule sparseIndices ![0, 2, 3]

example : tickDiff (sparseSeries.timestamps 0) (sparseSeries.timestamps 1) = 1000 ∧
    tickDiff (sparseSeries.timestamps 1) (sparseSeries.timestamps 2) = 500 := by
  decide

/-- Sparse on-grid series still round-trip identically under floor discretization. -/
example : halfSecondSchedule.discretize sparseSeries = sparseSeries :=
  halfSecondSchedule.discretize_ofSparseSchedule sparseIndices _

/-- An arbitrary irregular series with an off-grid observation at `-1 ms` (1969-12-31 23:59:59.999Z). -/
private def irregularTimes : Fin 3 → Ticks .utcInstant .millisecond :=
  ![⟨-1001⟩, ⟨-1⟩, ⟨750⟩]

private def irregularSeries : Series 3 (Ticks .utcInstant .millisecond) ℝ :=
  Series.ofColumns irregularTimes ![-1.002, 0.998, 2.5]

private def oneSecondSchedule : TickSchedule .utcInstant .second :=
  TickSchedule.epochUnit .utcInstant .second

example : oneSecondSchedule.exactIndexOf? (irregularTimes 1) = none := by
  decide

example : oneSecondSchedule.discretizeExact? irregularSeries = none := by
  change (traverseFinOption (fun i => oneSecondSchedule.exactIndexOf? (irregularSeries.timestamps i))).map _ = none
  have hnone : traverseFinOption (fun i => oneSecondSchedule.exactIndexOf? (irregularSeries.timestamps i)) = none :=
    traverseFinOption_eq_none_iff.mpr ⟨1, by decide⟩
  rw [hnone]
  rfl

private theorem irregularTimes_strictMono : StrictMono (fun i => (irregularTimes i).ticks) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

example : Operations.interpolateGrid? (toEpochSeconds irregularSeries).timestamps
    irregularSeries.values (epochSeconds (irregularTimes 1)) = some (0.998 : ℝ) :=
  strictMono_interpolateGrid?_sample irregularTimes_strictMono irregularSeries.values 1

/-! ## 3. Floor/bin discretization on negative epoch times and candidate-curve bridge -/

/-- Floor discretization of `-1 ms` lands in bin `-1` (`-1 s`), NOT bin `0`, with residual `999 ms`. -/
example : oneSecondSchedule.binIndexOf (⟨-1⟩ : Ticks .utcInstant .millisecond) = -1 ∧
    oneSecondSchedule.floorTickOf (⟨-1⟩ : Ticks .utcInstant .millisecond) = ⟨-1⟩ ∧
    oneSecondSchedule.binResidualNanos (⟨-1⟩ : Ticks .utcInstant .millisecond) = 999000000 := by
  decide

/-- Exact bin boundary `-1000 ms` stays in bin `-1`, while `-1001 ms` lands in bin `-2`. -/
example : oneSecondSchedule.binIndexOf (⟨-1000⟩ : Ticks .utcInstant .millisecond) = -1 ∧
    oneSecondSchedule.binIndexOf (⟨-1001⟩ : Ticks .utcInstant .millisecond) = -2 := by
  decide

/-- Uniform 86,400-second day binning aligns with Gregorian civil dates before the epoch. -/
example : (TickSchedule.uniformDays .utcInstant).binIndexOf
    (⟨-1⟩ : Ticks .utcInstant .millisecond) = -1 := by
  decide

#guard CivilDate.ofEpochDay
  ((TickSchedule.uniformDays .utcInstant).binIndexOf (⟨-1⟩ : Ticks .utcInstant .millisecond)) =
  ⟨1969, 12, 31⟩

/- Candidate-curve bridge: `f(t) = 2 * t + 1` matches `irregularSeries` exactly at its
   original off-grid times, so it is admitted on the 1-second floor-discretized series with
   time budget `1 s` and recorded-time value error at most `2 * 1 = 2`. -/
section CandidateBridge
noncomputable section

private def affineSignal (t : ℝ) : ℝ := 2 * t + 1

private theorem affineSignal_lipschitz : LipschitzWith 2 affineSignal := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  have h : affineSignal x - affineSignal y = 2 * (x - y) := by
    unfold affineSignal; ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rfl

private theorem irregularSeries_exact_values (i : Fin 3) :
    nndist (affineSignal (epochSeconds (irregularSeries.timestamps i))) (irregularSeries.values i) ≤ 0 := by
  change dist (affineSignal (epochSeconds (irregularSeries.timestamps i))) (irregularSeries.values i) ≤ 0
  rw [Real.dist_eq]
  fin_cases i <;>
    norm_num [affineSignal, epochSeconds, irregularSeries, irregularTimes, Series.ofColumns,
      Series.timestamps, Series.values, Ticks.denote, TickUnit.nanosecondsPerTick]

example : affineSignal ∈
    candidates (errorModel (kind := .utcInstant) (unit := .second) (id : ℝ → ℝ))
      (oneSecondSchedule.discretize irregularSeries)
      (fun _ => True) ⟨oneSecondSchedule.stepBudget, 0⟩ :=
  oneSecondSchedule.discretize_mem_candidates irregularSeries id trivial trivial
    irregularSeries_exact_values

example (i : Fin 3) :
    nndist (affineSignal (epochSeconds ((oneSecondSchedule.discretize irregularSeries).timestamps i)))
      (irregularSeries.values i) ≤ 0 + 2 * oneSecondSchedule.stepBudget :=
  oneSecondSchedule.discretize_recorded_value_error_le irregularSeries id affineSignal_lipschitz
    (validTimes := fun _ => True) trivial (eligible := fun _ _ => True) trivial
    irregularSeries_exact_values i

end
end CandidateBridge

/-! ## 4. Bounded-word overflow and negative floor underflow -/

/-- Year-2038 `Int32` schedule overflow: `2147483646 + 2 * 1 = 2147483648 > Int32.maxValue`. -/
private def nearY2038Schedule : TickSchedule .utcInstant .second :=
  ⟨⟨2147483646⟩, 1, by decide⟩

example : ∃ payloads, nearY2038Schedule.timesBounded .int32 2 = .ok payloads :=
  (nearY2038Schedule.timesBounded_exists_iff_endpoints .int32 (by decide)).mpr
    ⟨by decide, by decide⟩

example : nearY2038Schedule.timesBounded .int32 3 = .error .outOfRange := by
  apply traverseFinExcept_eq_error_iff.mpr
  refine ⟨⟨2, by decide⟩, ?_, ?_⟩
  · exact (nearY2038Schedule.atIndexBounded_eq_outOfRange_iff .int32 2).mpr (by decide)
  · intro j hj
    fin_cases j
    · exact ⟨WordFormat.int32.ofInt (nearY2038Schedule.atIndex 0).ticks (by decide),
        (nearY2038Schedule.atIndexBounded_eq_ok_iff .int32 0 _).mpr (by decide)⟩
    · exact ⟨WordFormat.int32.ofInt (nearY2038Schedule.atIndex 1).ticks (by decide),
        (nearY2038Schedule.atIndexBounded_eq_ok_iff .int32 1 _).mpr (by decide)⟩
    · exact absurd hj (by decide)

/-- Negative floor underflow: `Int64.minValue` nanoseconds fits in `Int64`, but flooring it
    onto a 1000-nanosecond schedule produces `-9223372036854776000 < Int64.minValue`.
    Checked `discretizeWord` reports `.error .outOfRange` instead of wrapping. -/
private def microStepNanoSchedule : TickSchedule .utcInstant .nanosecond :=
  ⟨⟨0⟩, 1000, by decide⟩

private def minInt64NanoSeries : Series 1 (Ticks .utcInstant .nanosecond) Int :=
  Series.ofColumns ![⟨Int64.minValue.toInt⟩] ![42]

example : WordFormat.int64.InRange (minInt64NanoSeries.timestamps 0).ticks := by
  decide

example : ¬ ∃ s', microStepNanoSchedule.discretizeWord .int64 minInt64NanoSeries = .ok s' := by
  rw [microStepNanoSchedule.discretizeWord_exists_iff .int64 minInt64NanoSeries]
  intro h
  exact (by decide : ¬ WordFormat.int64.InRange
    (microStepNanoSchedule.floorTickOf (minInt64NanoSeries.timestamps 0)).ticks) (h 0)

#guard match microStepNanoSchedule.discretizeWord .int64 minInt64NanoSeries with
  | .error .outOfRange => true
  | _ => false

-- Unsigned `UInt64` rejects pre-1970 negative timestamps explicitly.
#guard match toWordTimestamps .uint64 .millisecond .exact
    (Series.ofColumns ![halfSecondBeforeEpoch] ![1]) with
  | .error .outOfRange => true
  | _ => false

/-! ## 5. Instant vs local reading, DST fold, calendar months, and `DatetimeInterop` bridge -/

/-- A one-hour fall-back DST transition at `t = 3600 s` (offset `+3600 s` -> `0 s`) creates a
    repeated local wall reading `wall = 3600 s` with two distinct `.utcInstant` preimages.
    This is why `.localReading` and `.utcInstant` are kept distinct and why DST-adjusted local
    days are not fixed-duration `TickSchedule`s. -/
private def fallbackTransition : Transition :=
  ⟨⟨3600 * 1000000000⟩, Offset.ofSeconds 0⟩

private def fallbackSchedule : Schedule :=
  ⟨⟨0⟩, ⟨10800 * 1000000000⟩, Offset.ofSeconds 3600, [fallbackTransition], by decide⟩

example : (Silmaril.Numeric.TimeZone.Rules.scheduled fallbackSchedule).candidates
    ⟨3600 * 1000000000⟩ = [⟨0⟩, ⟨3600 * 1000000000⟩] := by
  decide

/-- Calendar months have variable lengths (28, 29, 31 days), so monthly stepping is not a
    constant-step `TickSchedule`; use `Numeric.Duration.Calendar` / `Gregorian.Month`. -/
example : Silmaril.Numeric.Gregorian.daysInMonth 2023 2 = 28 ∧
    Silmaril.Numeric.Gregorian.daysInMonth 2024 2 = 29 ∧
    Silmaril.Numeric.Gregorian.daysInMonth 2024 1 = 31 := by
  have h2023 : Silmaril.Numeric.Gregorian.isLeapYear 2023 = false := by
    by_contra h
    have htrue : Silmaril.Numeric.Gregorian.isLeapYear 2023 = true := by
      cases hc : Silmaril.Numeric.Gregorian.isLeapYear 2023 <;> simp_all
    have hdiv := (Silmaril.Numeric.Gregorian.isLeapYear_iff 2023).mp htrue
    omega
  have h2024 : Silmaril.Numeric.Gregorian.isLeapYear 2024 = true :=
    (Silmaril.Numeric.Gregorian.isLeapYear_iff 2024).mpr ⟨by omega, Or.inl (by omega)⟩
  simp [Silmaril.Numeric.Gregorian.daysInMonth_eq, h2023, h2024]

/-- Thin `Formats.DatetimeInterop` bridge: project MessagePack timestamps (including a negative
    pre-epoch instant), lift to a datetime series, encode to checked millisecond `Int64` payloads,
    and round-trip back to the identical nanosecond series. -/
private def msgpackProjections :
    Series 2 (Silmaril.Formats.DatetimeInterop.Projection Silmaril.Formats.MessagePack.Timestamp) Int :=
  Series.ofColumns
    ![Silmaril.Formats.DatetimeInterop.ofMessagePack ⟨-1, ⟨500000000, by decide⟩⟩,
      Silmaril.Formats.DatetimeInterop.ofMessagePack ⟨0, ⟨250000000, by decide⟩⟩]
    ![10, 20]

private def interopSeries : Series 2 Silmaril.Formats.DatetimeInterop.Nanoseconds Int :=
  Interop.ofProjections msgpackProjections

#guard (interopSeries.timestamps 0).ticks = -500000000 ∧
  (interopSeries.timestamps 1).ticks = 250000000

#guard match Interop.toInteropInt64 .millis interopSeries with
  | .ok encoded =>
    encoded.timestamps 0 = -500 && encoded.timestamps 1 = 250 &&
    (Interop.ofInteropInt64 .millis encoded).timestamps 0 = interopSeries.timestamps 0 &&
    (Interop.ofInteropInt64 .millis encoded).timestamps 1 = interopSeries.timestamps 1
  | .error _ => false

/-- Kernel-checked roundtrip of an explicit nominal nanosecond series across `DatetimeInterop`. -/
private def nominalNanoSeries : Series 2 Silmaril.Formats.DatetimeInterop.Nanoseconds Int :=
  Series.ofColumns ![⟨-500000000⟩, ⟨250000000⟩] ![10, 20]

example : ∃ encoded, Interop.toInteropInt64 .millis nominalNanoSeries = .ok encoded ∧
    Interop.ofInteropInt64 .millis encoded = nominalNanoSeries := by
  have hok : Interop.toInteropInt64 .millis nominalNanoSeries =
      .ok (Series.ofColumns ![-500, 250] ![10, 20]) := by
    apply Interop.toInteropInt64_eq_ok_iff.mpr
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i <;> decide
  exact ⟨_, hok, Interop.ofInteropInt64_toInteropInt64 hok⟩

/-! ## 6. Shared `Grid` bridge: unit/nano/seconds grids and strict ↔ positive-gap roundtrip -/

/-- Unit and nano `Grid.PosTickGrid ℤ` views agree on scheduled ticks, bins, and exactness. -/
example : halfSecondSchedule.toUnitGrid.edivIndex (-1) = 0 ∧
    halfSecondSchedule.toNanoGrid.edivIndex (-1000000) = 0 ∧
    oneSecondSchedule.toNanoGrid.edivIndex (epochNanos (⟨-1⟩ : Ticks .utcInstant .millisecond)) = -1 ∧
    oneSecondSchedule.toNanoGrid.edivTime (epochNanos (⟨-1⟩ : Ticks .utcInstant .millisecond)) =
      -1000000000 ∧
    oneSecondSchedule.toNanoGrid.edivExactIndex?
      (epochNanos (⟨-1000⟩ : Ticks .utcInstant .millisecond)) = some (-1) := by
  decide

/-- Real-time seconds grid (`toSecondsGrid`) agrees with nanosecond integer binning and scaling. -/
example : oneSecondSchedule.toSecondsGrid.floorIndex (epochSeconds (irregularTimes 1)) = -1 ∧
    oneSecondSchedule.toSecondsGrid.floorTime (epochSeconds (irregularTimes 1)) = (-1 : ℝ) ∧
    oneSecondSchedule.toSecondsGrid.floorOffset (epochSeconds (irregularTimes 1)) =
      (999 : ℝ) / 1000 := by
  rw [oneSecondSchedule.toSecondsGrid_floorIndex_epochSeconds,
    oneSecondSchedule.toSecondsGrid_floorTime_epochSeconds,
    oneSecondSchedule.toSecondsGrid_floorOffset_epochSeconds]
  refine ⟨by decide, ?_, ?_⟩
  · norm_num [oneSecondSchedule, irregularTimes, TickSchedule.floorTickOf, TickSchedule.atIndex,
      TickSchedule.binIndexOf, TickSchedule.epochUnit, TickSchedule.toUnitGrid,
      TickSchedule.toNanoGrid, TickSchedule.stepNanos, Grid.PosTickGrid.edivIndex,
      Grid.TickGrid.atInt_int, epochSeconds, epochNanos, Ticks.denote, TickUnit.nanosecondsPerTick]
  · norm_num [oneSecondSchedule, irregularTimes, TickSchedule.binResidualNanos,
      TickSchedule.epochUnit, TickSchedule.toNanoGrid, TickSchedule.stepNanos,
      Grid.PosTickGrid.edivOffset, epochNanos, Ticks.denote, TickUnit.nanosecondsPerTick]

example : oneSecondSchedule.toSecondsGrid.discretizeRealTime (toEpochSeconds irregularSeries) =
    toEpochSeconds (oneSecondSchedule.discretize irregularSeries) :=
  oneSecondSchedule.toSecondsGrid_discretizeRealTime_toEpochSeconds irregularSeries

/-- Strict ↔ positive-gap datetime roundtrip over signed nanosecond epoch coordinates
    crossing the Unix epoch (`-1001 ms`, `-1 ms`, `+750 ms` → gaps `1.0 s`, `0.751 s`). -/
private def irregularEpochNanos : Fin 3 → ℤ :=
  (toEpochNanos irregularSeries).timestamps

private def irregularStrictNanos : Grid.StrictSchedule 3 ℤ :=
  ⟨irregularEpochNanos, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide⟩

private def irregularGapNanos : Grid.GapSchedule 2 ℤ :=
  irregularStrictNanos.toGapSchedule

example : irregularGapNanos.start = -1001000000 ∧
    irregularGapNanos.gaps 0 = 1000000000 ∧
    irregularGapNanos.gaps 1 = 751000000 := by
  decide

example : irregularGapNanos.toStrictSchedule = irregularStrictNanos ∧
    irregularGapNanos.toStrictSchedule.toGapSchedule = irregularGapNanos :=
  ⟨Grid.StrictSchedule.toStrictSchedule_toGapSchedule irregularStrictNanos,
    Grid.GapSchedule.toGapSchedule_toStrictSchedule irregularGapNanos⟩

example : ofEpochNanosSeries .utcInstant (irregularGapNanos.expandSeries irregularSeries.values) =
    toNanoseconds irregularSeries := by
  have htimes : irregularGapNanos.toTimes = (toEpochNanos irregularSeries).timestamps :=
    congrArg Grid.StrictSchedule.times
      (Grid.StrictSchedule.toStrictSchedule_toGapSchedule irregularStrictNanos)
  change ofEpochNanosSeries .utcInstant (Series.ofColumns irregularGapNanos.toTimes irregularSeries.values) =
    toNanoseconds irregularSeries
  rw [htimes]
  exact ofEpochNanosSeries_toEpochNanos irregularSeries

example : Operations.forwardDiff
      (fun j => epochSeconds (ofEpochNanos .utcInstant (irregularGapNanos.toTimes j))) 0 = (1 : ℝ) ∧
    Operations.forwardDiff
      (fun j => epochSeconds (ofEpochNanos .utcInstant (irregularGapNanos.toTimes j))) 1 =
        (751 : ℝ) / 1000 := by
  rw [gapSchedule_ofEpochNanos_forwardDiff, gapSchedule_ofEpochNanos_forwardDiff]
  norm_num [irregularGapNanos, irregularStrictNanos, irregularEpochNanos, irregularSeries,
    irregularTimes, Grid.StrictSchedule.toGapSchedule, Operations.forwardDiff,
    Operations.segmentLeft, Operations.segmentRight, toEpochNanos, Series.mapTime,
    Series.map, Series.ofRows, Series.ofColumns, Series.timestamps, epochNanos,
    Ticks.denote, TickUnit.nanosecondsPerTick]

end Silmaril.Data.TimeSeries.Datetime.Examples
