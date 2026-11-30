# Fixed, calendar-relative and measured durations

| Lean module | Contract | Scope and sources |
| --- | --- | --- |
| `Numeric.Duration.Fixed` | A signed integer tick count in a positive rational period, with an explicit sign policy and optional inclusive representation bounds. Checked rescaling and addition use unbounded integer intermediates. | Common units and same-kind coordinate differences reuse [Timestamp.Ticks](timestamp.md). The count-and-period model follows [C++ draft N4950, time.duration](https://timsong-cpp.github.io/cppwp/n4950/time.duration). This Lean API explicitly checks representation and precision. |
| `Numeric.Duration.Calendar` | Apply signed months and then signed civil days at a Gregorian anchor, under an explicit month-end policy and timezone resolver. Successful application stays within both endpoint supports. | Month shifting uses [Lean's pinned Std date API](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Std/Time/Date/PlainDate.lean). Clip and reject correspond to the day-overflow choices in [Temporal's ISO date addition](https://tc39.es/proposal-temporal/#sec-temporal-addisodate). The existing [Gregorian](gregorian-civil-date.md) and [timezone](time-zone-rules.md) modules supply wall readings and offset schedules. |
| `Numeric.Duration.Measured` | An inclusive uncertainty interval in the coordinate ticks of a supplied clock instance and origin. Accuracy assumptions give subtraction and composition bounds. | Epoch and source resolution are inspired by [POSIX.1-2024 clock interfaces](https://pubs.opengroup.org/onlinepubs/9799919799/functions/clock_getres.html). Accuracy allowances are supplied by the caller. See [JCGM 200:2012 §§2.13, 2.26, 4.14](https://www.bipm.org/en/committees/jc/jcgm/publications) for metrology terminology. |
| `Formats.Parquet.Timestamp.Duration` | Decode two signed payloads under one UTC-adjusted timestamp descriptor and report their nominal Unix difference as a checked fixed duration. | The caller associates the payloads with the checked leaf. The profile follows [Parquet Format 2.14.0 TIMESTAMP](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L361-L476). Local timestamps are refused. Encoding Parquet's legacy `INTERVAL` is outside this profile. |

## Fixed durations

A stored count `c` denotes `c × numerator / denominator` nanoseconds. The
period can represent subnanosecond ticks and need not be reduced. Exact mode
rejects a fractional destination count. Floor, ceiling and toward-zero use
signed integer rounding, with errors strictly smaller than one destination
tick. Sign and bounds apply after rounding, so a negative fraction that
rounds to zero can fit a nonnegative representation. Exact precision failure
takes precedence over range failure. Checked composition adds the source
ratios before rounding once, and same-period addition checks the integer sum.

The theorem header characterizes exact conversion and addition, proves
round trips and chained exact conversion, bounds each rounding error, and
characterizes precision and range refusals. Same-period addition is associative
when the intermediate sums of both parenthesizations fit.

## Calendar-relative durations

A calendar delta is evaluated at a nominal Unix anchor. Month shifting retains
the wall time of day and either clips the day of month or rejects the shift.
Civil days then advance along the wall coordinate. The supplied resolver
rejects missing preimages and controls folds through unique, earliest or latest
selection. The same resolver applies to a zero delta, so a repeated wall
reading can resolve to a different instant. A bounded schedule can refuse an
anchor or target outside its horizon.

If active offsets lie in `[lo, hi]`, a successful nominal elapsed difference
lies within `hi - lo` nanoseconds of the shifted wall displacement. A fixed
offset makes those differences equal. A one-day displacement can yield 23
nominal hours at a spring transition. The regressions also cover clipping
across a leap February, a nonexistent target, and both sides of a fold.
The profile works on nominal Unix coordinates, with physical elapsed time
across leap events left to a clock or timescale model.

## Measured durations

The caller supplies a concrete clock identity and origin identity. A reset
that changes the origin needs a distinct origin value. Readings and interval
operations require the same clock and origin. Each reading carries separate
nonnegative allowances below and above its reported count.

If both actual counts lie in their respective intervals, stop minus start
lies in the computed elapsed interval. Adjacent intervals can be added.
Subtracting the outer endpoints gives a tighter or equal bound because the
shared reading cancels. Calibration, monotonicity, and cross-origin
synchronization are outside this contract.

The clock's coordinate period scales its counts. Resolution describes the
source's reported granularity. The accuracy allowances model the possible
underlying count. Rounding is a separate choice when reporting the
difference of the central counts in a target fixed unit. The source's
resolution alone supplies no accuracy allowance or rounding rule.

## Build

```sh
lake build --wfail \
  +Silmaril.Numeric.Duration.Fixed.Tests \
  +Silmaril.Numeric.Duration.Calendar.Tests \
  +Silmaril.Numeric.Duration.Measured.Tests \
  +Silmaril.Formats.Parquet.Timestamp.Duration.Tests
```
