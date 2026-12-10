# Datetime time series and floor discretization

`Silmaril.Data.TimeSeries.Datetime` provides a standalone foundational datetime bridge for
time-series coordinates, positive fixed-duration tick schedules, sparse vs explicit timestamp
series, Euclidean floor/bin discretization, and bounded-word overflow checks, built directly on
the existing canonical libraries:

- [`Silmaril.Data.TimeSeries.Datetime.Defs`](../../../Silmaril/Data/TimeSeries/Datetime/Defs.lean)
  and [`Thms`](../../../Silmaril/Data/TimeSeries/Datetime/Thms.lean): exact epoch coordinates,
  uniform positive fixed-duration `TickSchedule`, floor/bin discretization, bounded-word
  overflow checks, and bridges to `Data.TimeSeries`.
- [`Silmaril.Data.TimeSeries.Datetime.Interop.Defs`](../../../Silmaril/Data/TimeSeries/Datetime/Interop/Defs.lean)
  and [`Thms`](../../../Silmaril/Data/TimeSeries/Datetime/Interop/Thms.lean): thin scalar bridge
  to `Formats.DatetimeInterop` (`Projection`, `encode`, `decode`) and agreement with
  `UnixClock.unixSeconds` and `UnixInterop.tickSeconds`.
- [`Silmaril.Data.TimeSeries.Datetime.Examples`](../../../Silmaril/Data/TimeSeries/Datetime/Examples.lean):
  checked examples covering negative epoch times, regular/sparse/irregular series, candidate
  curves, bounded-word overflow/underflow, DST folds, calendar months, and interop roundtrips.

## Coordinates and epoch kinds

Timestamps reuse `Silmaril.Numeric.Timestamp.Ticks kind unit` without introducing any parallel
datetime or date type:

- `epochNanos : Ticks kind unit → Int` is the exact signed integer epoch coordinate in
  nanoseconds (`t.denote.ticks`), with nanosecond inverse `ofEpochNanos : Kind → Int → Ticks kind .nanosecond`.
- `epochSeconds : Ticks kind unit → ℝ` is the exact real-second coordinate
  `(t.denote.ticks : ℝ) / 1000000000` (definitionally equal to `UnixClock.unixSeconds` when
  `kind = .utcInstant`).
- `toEpochNanos`, `ofEpochNanosSeries`, `toNanoseconds`, `toEpochSeconds`, `rescaleSeries?`,
  `toCivilTimes`, `ofCivilTimes?`, `ofWordTimestamps`, and `toWordTimestamps` lift coordinate
  conversions onto `Series n _ Value`.
- `errorModel decodeValue` instantiates `ErrorModel.ofDecode epochSeconds decodeValue`.

The `Timestamp.Kind` index stays explicit throughout:

- `.utcInstant` counts nominal Unix ticks from 1970-01-01 00:00:00 UTC on uniform
  86,400-second days. It has **no leap seconds**; physical TAI/UTC coordinates and leap-second
  fibers require `Silmaril.Numeric.UnixClock`.
- `.localReading` counts wall-clock ticks from local 1970-01-01 00:00:00 on uniform
  86,400-second days. It has **no time-zone or DST adjustments**; resolving wall readings to
  instants (including DST gaps and folds) requires `Silmaril.Numeric.TimeZone`.

## Regular schedules, sparse selection, and explicit timestamps

`TickSchedule kind unit` pairs an anchor `origin : Ticks kind unit` with a strictly positive
integer tick step (`step : Int`, `step_pos : 0 < step`). Constructors `ofDuration` and
`ofFixedDuration?` bridge directly from `Silmaril.Numeric.Duration.Fixed.Value`.

All three patterns share the existing `Series n (Ticks kind unit) Value` type without introducing
duplicate generic ordering or gap-schedule types:

1. **Dense regular** (`schedule.ofSchedule values`): timestamps are `schedule.atIndex 0, ...,
   schedule.atIndex (n - 1)`. Under `toEpochSeconds`, the timestamp column equals
   `Operations.uniformTimes (epochSeconds schedule.origin) schedule.stepSeconds n`, so
   `forwardSlope?_ofSchedule` specializes `Operations.forwardSlope?`.
2. **Sparse on-grid selection** (`schedule.ofSparseSchedule indices values`): timestamps are
   `schedule.atIndex (indices i)` for signed integer indices `indices : Fin n → Int` (allowing
   negative pre-origin indices and omitted ticks). Strict monotonicity of timestamps is
   equivalent to `StrictMono indices` (`strictMono_select_iff`).
3. **Arbitrary explicit timestamps** (any `Series n (Ticks kind unit) Value`): timestamps need
   not lie on any schedule (`exactIndexOf? = none`, `discretizeExact? = none`). Any strictly
   increasing timestamp column (`StrictMono (fun i => (times i).ticks)`) yields defined
   `Operations.forwardSlope?` at every adjacent pair (`strictMono_forwardSlope?_isSome`) and
   exact sample lookup under `Operations.interpolateGrid?` (`strictMono_interpolateGrid?_sample`).

Because `TickSchedule` steps by a constant integer multiple of `unit`, it models fixed-duration
cadences (such as 500 ms, 10 s, or uniform 86,400-second days), **not** variable-length calendar
months or years (28/29/30/31 days, 365/366 days — use `Numeric.Duration.Calendar` or
`Numeric.Gregorian.Month`) and **not** DST-adjusted local days (23/24/25 hours — use
`Numeric.TimeZone`).

## Floor / bin discretization (including negative epoch times)

Discretization uses Euclidean floor division toward $-\infty$ (`Int.ediv` with positive divisor),
never truncation toward zero:

- `schedule.binIndex t` and cross-unit `schedule.binIndexOf t` map every timestamp `t` (positive,
  zero, or negative) to the unique `k : Int` satisfying half-open bin containment
  `(schedule.atIndex k).ticks ≤ t.ticks < (schedule.atIndex (k + 1)).ticks` (`binIndex_eq_iff`,
  `binIndexOf_eq_iff`).
- For example, on a 1-second epoch schedule, `-1 ms` (1969-12-31 23:59:59.999 UTC) maps to bin
  `-1` (`-1 s`, residual `999_000_000 ns`), not bin `0`. Every bin has exact width `step` across
  zero (`binIndex_add_mul_step`).
- `floorTickOf` is idempotent, rounds off-grid timestamps down by strictly less than `stepSeconds`,
  round-trips identically on both dense regular (`discretize_ofSchedule`) and sparse on-grid
  (`discretize_ofSparseSchedule`) series, preserves `Monotone`, and preserves `StrictMono`
  whenever consecutive timestamps are separated by at least `schedule.stepNanos`.
- `TickSchedule.epochUnit` matches `UnixRepresentation.quantize _ target .floor`.
- `TickSchedule.uniformDays` aligns bin indices with proleptic Gregorian civil dates via
  `Gregorian.CivilDate.ofEpochDay` (including negative pre-1970 epoch days).
- `discretize_mem_candidates` and `discretize_recorded_value_error_le` bridge floor-discretized
  series directly into `Data.TimeSeries.candidates` and `recorded_value_error_le` with time
  budget `schedule.stepBudget`.

## Overflow and bounded representations

All schedule and discretization arithmetic executes in unbounded `Int` first, then checks
fixed-width word bounds via `Silmaril.Numeric.UnixRepresentation.WordFormat` (`int32`, `int64`,
`uint64`), returning `.error .outOfRange` instead of wrapping:

- `timesBounded_exists_iff_endpoints` gives an $O(1)$ overflow check for nonempty schedules:
  every tick in `schedule.times n` fits in `format` if and only if both `schedule.origin` and
  `schedule.atIndex (n - 1)` satisfy `format.InRange`.
- `discretizeWord_exists_iff` catches **negative floor underflow**: even when an input timestamp
  fits in `Int64` (such as `Int64.minValue` nanoseconds), flooring it onto a coarser step (such
  as `1000 ns`) yields `-9223372036854776000 < Int64.minValue`, which `discretizeWord .int64`
  reports as `.error .outOfRange`.
- Unsigned `WordFormat.uint64` explicitly rejects all pre-1970 negative timestamps as
  `.error .outOfRange`.

## Shared `Grid` delegation (`toUnitGrid`, `toNanoGrid`, `toSecondsGrid`)

`TickSchedule` delegates all shared integer-lattice indexing and Euclidean floor/bin
discretization directly to `Silmaril.Data.TimeSeries.Grid.PosTickGrid` rather than duplicating
a parallel grid implementation:

- `schedule.toUnitGrid : Grid.PosTickGrid ℤ` (`⟨⟨origin.ticks, step⟩, step_pos⟩`) backs
  `atIndex`, `times`, `select`, `binIndex`, `floorTick`, `binResidual`, and `exactIndex?`.
- `schedule.toNanoGrid : Grid.PosTickGrid ℤ` (`⟨⟨origin.denote.ticks, stepNanos⟩, stepNanos_pos⟩`)
  backs cross-unit `binIndexOf`, `binResidualNanos`, `exactIndexOf?`, `discretizeBins`, and
  `toEpochNanos_discretize`.
- `schedule.toSecondsGrid : Grid.PosTickGrid ℝ` (`⟨⟨epochSeconds origin, stepSeconds⟩, stepSeconds_pos⟩`)
  scales `toNanoGrid.toReal` by `10⁻⁹` (`toSecondsGrid_atInt_eq_toNanoGrid`), and agrees
  identically with nanosecond integer binning (`toSecondsGrid_floorIndex_epochSeconds`,
  `toSecondsGrid_floorTime_epochSeconds`, `toSecondsGrid_floorOffset_epochSeconds`,
  `toSecondsGrid_discretizeRealTime_toEpochSeconds`).
- `Grid.StrictSchedule n ℤ` and `Grid.GapSchedule k ℤ` instantiate directly on signed
  nanosecond epoch coordinates via `toEpochNanos` / `ofEpochNanosSeries`, with real-second
  bridges `strictSchedule_ofEpochNanos_strictMono` and `gapSchedule_ofEpochNanos_forwardDiff`.

Parquet, Feather, and SQLite table/cell profiles remain in their own profile modules.

## Checking

```sh
lake build --wfail \
  +Silmaril.Data.TimeSeries.Datetime.Thms \
  +Silmaril.Data.TimeSeries.Datetime.Interop.Thms \
  +Silmaril.Data.TimeSeries.Datetime.Examples
make check CHECK_TARGETS="+Silmaril.Data.TimeSeries.Datetime.Thms +Silmaril.Data.TimeSeries.Datetime.Interop.Thms +Silmaril.Data.TimeSeries.Datetime.Examples"
```
