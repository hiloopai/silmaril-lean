# Time series

Import `Silmaril.Data.TimeSeries` for typed observations, regular tick grids and
nonuniform gap schedules, datetime coordinates and fixed-duration schedules,
generic relational table encodings (and their grid agreement laws), curve
candidates, sampling, additive noise, exact finite operations, quantization,
and position and velocity compatibility.

Format-facing logical timestamp profiles for **Parquet**, **Arrow / Feather V2**,
**Feather V1**, and **SQLite** stay outside the core umbrella so core users do
not pull format closures; import `Silmaril.Formats.TimeSeriesTimestamp.Thms`
alongside `Silmaril.Data.TimeSeries` when decoding format cells, or
`Silmaril.Data.TimeSeries.Datetime.Interop.Thms` for `Formats.DatetimeInterop`
scalar projections.

The [core example](../../../Silmaril/Data/TimeSeries/Examples.lean) reads a typed
relational table, decodes columns to reals, and checks curve-candidate membership
and forward slope. The
[end-to-end integration example](../../../Silmaril/Data/TimeSeries/Integration/Examples.lean)
assembles typed relational tables across Parquet, Arrow / Feather V2, Feather V1,
and explicitly ordered SQLite queries, composes their logical cell decoders with
`ExplicitColumnSpec` to recover the same canonical `PackedSeries Instant Int`,
checks null/wall-clock/unordered-SQL/non-affinity rejections, compares explicit,
implicit, tick-index, and delta encodings, and contrasts missing ticks against
irregular off-grid timestamps and collision-preserving floor discretization.

## Installed imports

| Import | Scope |
| --- | --- |
| `Silmaril.Data.TimeSeries` | Full core umbrella (no `Formats.*` imports): observations, grids, datetime, relational projections & table encodings + grid agreement, operations, sampling, noise, curves, curve candidates, kinematics, quantization |
| `Silmaril.Data.TimeSeries.Thms` | Minimal core: `Observation`, `Series`, `Series.map`/`reindex`, `ErrorModel`, `candidates`, `exactCandidates` |
| `Silmaril.Data.TimeSeries.Grid.Thms` | `TickGrid`, `PosTickGrid`, `IsContiguousTicks`, `StrictSchedule`, `GapSchedule`, `ofGaps`, real floor and integer Euclidean discretization |
| `Silmaril.Data.TimeSeries.Datetime.Thms` | `Ticks kind unit` coordinates (`epochNanos`, `epochSeconds`), `TickSchedule` (delegating to `Grid.PosTickGrid`), bounded-word checks, candidate bridges |
| `Silmaril.Data.TimeSeries.Relational.Encoding.Thms` | `PackedSeries`, `FailurePolicy`/`DuplicatePolicy`/`OrderPolicy`, `TableDecoder`, `TableCodec`, `ExplicitColumnSpec`, `ImplicitTimeSpec`, `TickIndexSpec`, `DeltaSpec`, `FormatRelation` & `Database` bridges |
| `Silmaril.Data.TimeSeries.Relational.Encoding.Grid.Thms` | Proved agreement of `ImplicitTimeSpec.uniform`, `TickIndexSpec.uniformNat`/`uniformInt`, and additive `DeltaSpec` with `Grid.TickGrid`, `Grid.ofGaps`, and `Grid.GapSchedule` |
| `Silmaril.Data.TimeSeries.Sampling.Thms` | `Series.sample`, `Series.ofColumns`, `Series.addNoise` |
| `Silmaril.Formats.TimeSeriesTimestamp.Thms` *(separate)* | Logical timestamp cell profiles for Parquet, Arrow / Feather V2, Feather V1, and SQLite (`Instant`, `LocalReading`, `DecodeError`, `EncodeError`, `Sqlite.requireOrdered`) |
| `Silmaril.Data.TimeSeries.Datetime.Interop.Thms` *(separate)* | Scalar `Formats.DatetimeInterop` projection / `Int64` bridges and `UnixClock.unixSeconds` / `UnixInterop.tickSeconds` agreement |

## From generic tables to observations and encodings

`Series n Time Value` has one observation at each index of `Fin n`.
`Series.ofTable table timeColumn valueColumn` and `Series.ofAlignedColumns`
project two typed columns directly from `Silmaril.Relational.Table` and
`AlignedColumns`, retaining source order and repeated timestamps. `Series.map`,
`mapTime`, and `mapValue` convert either axis, and `Series.reindex` selects
slices, subsamples, or permutations (with `Grid.reindex` delegating directly
to `Series.reindex`).

For variable-length and fallible relational tables,
`Silmaril.Data.TimeSeries.Relational.Encoding` interprets a table carrier into
`PackedSeries Time Value := Σ n, Series n Time Value` through a partial
`TableDecoder Table Time Value` (with relational reading `dec.Represents table ps`)
and lawful `TableCodec` (reusing `Silmaril.Godel.Codec`). Three orthogonal
policies stay explicit:

- **`FailurePolicy`**: `rejectInvalid` (default; any failing/null cell rejects
  the whole table and preserves exact length) vs `dropInvalid` (omits failing
  rows in relative order; under `ImplicitTimeSpec`, surviving rows keep their
  original row-index timestamp; under `DeltaSpec`, a missing delta always rejects
  while a missing value advances the cumulative clock).
- **`DuplicatePolicy`**: `allow`, `reject`, `keepFirst`, or `keepLast`.
- **`OrderPolicy`**: `preserveRowOrder`, `requireNonDecreasing`, or
  `requireStrictlyIncreasing`.

Four concrete table encoding schemes are provided and proved to agree with
`Grid` constructors in
[Relational.Encoding.Grid](../../../Silmaril/Data/TimeSeries/Relational/Encoding/Grid/Thms.lean):

1. **`ExplicitColumnSpec`**: explicit timestamp and value columns in any typed
   schema (extra metadata columns permitted), parameterized by fallible scalar
   decoders `Cell → Option Time` and `Cell → Option Value`, with `AlignedColumns`
   equivalence, `ColumnMap` pullback, and keyed `Relational.orderRows`
   (`decodeOrderedRows`).
2. **`ImplicitTimeSpec`**: value-only column plus an index-to-time map
   `timeAt : Nat → Time`. `ImplicitTimeSpec.uniform` agrees identically with
   `Grid.TickGrid.atNat`, `schedule`, and `expandSeries`, and forms a lawful
   `TableCodec` on `{ps // MatchesSchedule timeAt ps}`.
3. **`TickIndexSpec`**: explicit tick-index and value columns mapped through
   `tickToTime`. `uniformNat` and `uniformInt` agree with
   `Grid.TickGrid.expandSparseSeries` and `selectInt`, naturally representing
   sparse on-grid series with omitted ticks.
4. **`DeltaSpec`**: cumulative timestamp deltas from an origin. Additive delta
   tables with initial delta `0` followed by `s.gaps` agree identically with
   `Grid.ofGaps` and `Grid.GapSchedule.expandSeries`.

`TableDecoder.formatRelation` lifts any byte-to-table
`Silmaril.Relational.FormatRelation` to a byte-to-series relation, and
`decodePackedDatabase` / `decodeDependentDatabase` decode named tables from
`Silmaril.Relational.Database`.
[Relational adapter](../../../Silmaril/Data/TimeSeries/Relational/Thms.lean)
· [Relational encodings](../../../Silmaril/Data/TimeSeries/Relational/Encoding/Thms.lean)
· [Encoding README](../../../Silmaril/Data/TimeSeries/Relational/Encoding/README.md)
· [Encoding–Grid agreement](../../../Silmaril/Data/TimeSeries/Relational/Encoding/Grid/Thms.lean)

## Format profiles: Parquet, Feather, and SQLite

`Silmaril.Formats.TimeSeriesTimestamp` supplies checked logical timestamp cell
decoders (`decodeCell` with structured `Except DecodeError` and `decodeCell?`
returning `Option Instant` for direct composition into `ExplicitColumnSpec`),
decoders into `Instant := Numeric.Timestamp.Ticks .utcInstant .nanosecond`, and
separate `LocalReading` decoders for wall-clock columns:

- **Parquet**: `Parquet.Descriptor` (`TIMESTAMP` at `millis`, `micros`, `nanos`)
  over nullable `Int64` cells or typed leaf slots. `isAdjustedToUTC = true`
  decodes to `Instant`; `isAdjustedToUTC = false` is rejected as
  `.wallClockNotInstant` and handled separately via `Parquet.decodeLocalCell`.
- **Arrow / Feather V2**: `ColumnarTimestamp.Arrow.Metadata` (`second`,
  `millisecond`, `microsecond`, `nanosecond`) over nullable `Int64` cells or
  `Arrow.TimestampBatch` slots, parameterized by `TimezonePolicy`
  (`.anyNonEmpty` for Arrow Columnar 1.5 display-zone semantics, or `.utcOnly`
  requiring `some "UTC"`). Absent or empty timezones are rejected as wall-clock
  readings (`Arrow.decodeLocalCell`).
- **Feather V1**: `Feather.V1.Category.Temporal` (`unitCode ∈ 0..3`, `INT64`
  `Fixed.Scalar` cells, and `Physical.PhysicalColumn`) lifted to Arrow metadata;
  empty timezone `""`, `.date`, `.time`, and non-`INT64` scalars are rejected on
  the instant path.
- **SQLite**: explicitly tagged `Sqlite.Profile.unixSecondsInt64` (actual
  `SqlValue.integer` cells) or `Sqlite.Profile.iso8601Utf8Text` (UTF-8
  `SqlValue.text` parsed by `Formats.ISO8601.parse` with explicit known offset
  `Z` or `±HH:MM` and up to 9 fractional digits). Timestamp meaning is never
  inferred from SQLite affinity, and `Sqlite.requireOrdered` / `requireOrdered?`
  accepts `ResultRows.ordered` while rejecting unordered `bag` and `relation`
  query results.

See the [timestamp profiles guide](time-series-timestamp-profiles.md) and the
[datetime interoperability architecture](../numerics/datetime-architecture.md) for full
profile details and cross-format laws.

## Uniform grids, nonuniform gaps, datetime schedules, and discretization

`Silmaril.Data.TimeSeries.Grid` unifies complete regular schedules, sparse
subsampling, irregular gap schedules, and floor discretization:

- `TickGrid T` and `PosTickGrid T` (`0 < step`) generate dense schedules
  (`schedule`, `expandSeries`), sparse selections (`select`, `selectInt`,
  `expandSparseSeries`), and shifted slices (`sliceIndex`,
  `reindex_expandSeries_slice`). `IsContiguousTicks` distinguishes contiguous
  windows (`forwardDiff = step`) from sparse selections with missing ticks
  (`step < forwardDiff`).
- `StrictSchedule n T` and `GapSchedule k T` (`start` plus `k` strictly positive
  gaps reconstructed by `ofGaps`) are proved equivalent for nonempty schedules
  (`toGapSchedule_toStrictSchedule`, `toStrictSchedule_toGapSchedule`), with
  checked constructors `StrictSchedule.ofTimes?` and `GapSchedule.ofTimes?`.
- `PosTickGrid ℝ` provides half-open floor binning (`floorIndex`, `floorTime`,
  `floorOffset`, `exactIndex?`) on `[atInt k, atInt (k + 1))`, and
  `PosTickGrid ℤ` provides computable Euclidean-division binning (`edivIndex`,
  `edivTime`, `edivOffset`, `edivExactIndex?`), proved to agree identically
  under `ℤ → ℝ` coercion (`toReal_floorIndex`, `discretizeRealIndex_toReal`).

`Silmaril.Data.TimeSeries.Datetime` connects these grids directly to
`Numeric.Timestamp.Ticks kind unit` without inventing a parallel datetime type:

- `epochNanos`, `ofEpochNanos`, `epochSeconds`, `rescaleSeries?`,
  `toCivilTimes`/`ofCivilTimes?`, and `ofWordTimestamps`/`toWordTimestamps` lift
  coordinate conversions onto `Series`.
- `TickSchedule kind unit` models positive fixed-duration lattices (bridging
  from `Numeric.Duration.Fixed.Value` via `ofDuration` and `ofFixedDuration?`)
  and delegates directly to `Grid.PosTickGrid` via `toUnitGrid`, `toNanoGrid`,
  and `toSecondsGrid`, with proved agreement between integer nanosecond
  Euclidean binning and real-second floor binning
  (`toSecondsGrid_floorIndex_epochSeconds`,
  `toSecondsGrid_discretizeRealTime_toEpochSeconds`), plus lifts of
  `Grid.StrictSchedule` and `Grid.GapSchedule` on nanosecond coordinates
  (`strictSchedule_ofEpochNanos_strictMono`,
  `gapSchedule_ofEpochNanos_forwardDiff`).
- `discretize_mem_candidates` and `discretize_recorded_value_error_le` bridge
  floor-discretized datetime series into `Data.TimeSeries.candidates` with time
  budget `schedule.stepBudget`.

See the [datetime time-series guide](time-series-datetime.md) and
[Grid](../../../Silmaril/Data/TimeSeries/Grid/Thms.lean) for full theorem lists.

## Semantic boundaries and non-claims

- **Time units**: Timestamp coordinates use `Numeric.Timestamp.TickUnit`
  (`second`, `millisecond`, `microsecond`, `nanosecond`) with exact nanosecond
  denotation (`epochNanos`) and exact real-second projection (`epochSeconds`).
  Converting to a coarser unit requires exact divisibility unless a floor policy
  is explicitly chosen (`precisionLoss` is reported on misalignment).
- **Timezone and clock kind**: `Timestamp.Kind` is never erased. `.utcInstant`
  counts nominal Unix ticks on uniform 86,400-second days (no leap seconds;
  physical TAI/UTC and leap-second fibers require `Numeric.UnixClock`).
  `.localReading` counts wall-clock ticks on uniform 86,400-second days (no zone
  or DST rules; resolving wall readings including DST gaps and folds requires
  `Numeric.TimeZone` and `Formats.TZif`). Wall-clock columns never silently
  become instants. Fixed-duration `TickSchedule` does not model variable-length
  calendar months/years (`Numeric.Duration.Calendar`, `Numeric.Gregorian.Month`)
  or 23/25-hour DST local days.
- **Ordering**: Table row positions determine observation order by default
  (`Series.ofTable`, `OrderPolicy.preserveRowOrder`); repeated or out-of-order
  timestamps are allowed unless an explicit `OrderPolicy`, `DuplicatePolicy`, or
  `StrictSchedule`/`GapSchedule` check is applied. Keyed tables require an
  explicit enumeration (`Relational.orderRows` / `decodeOrderedRows`), and SQLite
  query results require `ResultRows.ordered` (rejecting unordered sets/bags).
  Operations that depend on order state their own contracts (e.g.
  `Operations.forwardSlope?` returns `none` at equal timestamps).
- **Null and range**: Missing/null cells are never silently coerced to zero;
  `FailurePolicy` explicitly selects strict rejection vs row dropping. Encoding
  checks unit alignment (`precisionLoss`) before signed/unsigned word bounds
  (`outOfRange`). Schedule and discretization arithmetic executes in unbounded
  `Int` before checking `WordFormat` bounds (`int32`, `int64`, `uint64`),
  catching negative floor underflow (e.g. flooring `Int64.minValue` onto a
  coarser step) and rejecting negative pre-1970 times under `uint64`. SQLite
  profiles inspect actual `SqlValue` storage classes without affinity coercion,
  and `ISO8601.UTCText` checks the 4-digit year range `0000–9999`.
- **Exact vs lossy discretization and no coalescing**: A missing tick on a
  uniform grid yields a noncontiguous sparse schedule (`forwardDiff > step`)
  whose timestamps still lie on the grid, so `discretizeExact?` succeeds with
  zero residual. Off-grid irregular timestamps return `discretizeExact? = none`
  and incur floor residual in `[0, step)` under half-open binning
  `[atInt k, atInt (k + 1))` (rounding negative values toward `-∞`, unlike
  nearest-point `Quantization.Uniform` which breaks midpoint ties upward).
  Discretization on `Series` preserves length, observation order, and all values:
  same-bin observations collide at equal snapped timestamps (`forwardDiff = 0`,
  `forwardSlope? = none`) and are **never coalesced**.
- **Logical vs file codec boundaries**: `Formats.TimeSeriesTimestamp` and
  `Data.TimeSeries.Relational.Encoding` define logical cell/table decoders and
  lift byte-to-table `FormatRelation`s; they do not add new binary file codecs.
  Wire framing, page compression, footers, IPC streams, and SQLite B-tree/record
  decoding remain owned by `Formats.Parquet`, `Formats.Arrow`,
  `Formats.Feather`, and `Formats.Sqlite`.

## Sampling, noise, operations, curves, and quantization

`Series.sample times f` records a supplied schedule and exact evaluations of `f`
(value column `Operations.sampleAt times f`). `series.addNoise ε` adds one value
error per index at the same timestamps, pushing forward joint (possibly
dependent) error vectors onto the value column. With a probability prior and a
Markov noise kernel, the random observation law is a probability measure
(Mathlib's joint-law construction returns the zero measure if s-finiteness
fails).
[Operations](../../../Silmaril/Data/TimeSeries/Operations/Defs.lean)
· [Sampling](../../../Silmaril/Data/TimeSeries/Sampling/Thms.lean)
· [Noise bridge](../../../Silmaril/Data/TimeSeries/Sampling/Noise/Thms.lean)

`ErrorModel.ofDecode decodeTime decodeValue` (or custom nonnegative losses)
defines componentwise `seriesError` budgets and `candidates`. Under metric
losses, `exactCandidates` is the zero-budget case, and for a `K`-Lipschitz
candidate, `recorded_value_error_le` bounds the recorded-time value error by
`budget.value + K * budget.time`. `continuousCandidates`, `smoothCandidates`,
`windowContinuousCandidates`, and `windowSmoothCandidates` pair candidates with
`Curves.OpenContinuous` / `OpenSmooth` and closed window bundles (requiring
positive length for smooth windows), and `Series.DerivativeCompatible` checks
position and velocity in a real normed vector space.
[Error and candidate laws](../../../Silmaril/Data/TimeSeries/Thms.lean)
· [Curve candidates](../../../Silmaril/Data/TimeSeries/CurveCandidates/Thms.lean)
· [Curves](../../../Silmaril/Data/TimeSeries/Curves/Thms.lean)
· [Kinematics](../../../Silmaril/Data/TimeSeries/Kinematics/Thms.lean)

`Quantization.uniformSeries` rounds times and values to nearest integer grid
points (midpoint ties broken upward) and admits the original Lipschitz function
via `Quantization.uniformSeries_mem_candidates` (with
`PosTickGrid.ofUniform u 0` sharing the same tick lattice `u.decode`).
`Quantization.mem_candidates_of_recorded_error` transfers recorded-time bounds
to latent schedules. The uniform grids here use unbounded integers and exact
real arithmetic; binary64 quantization has its own
[floating-point theorems](../../../Silmaril/Numeric/Ieee754/Quantization/Thms.lean).
[Quantization bridge](../../../Silmaril/Data/TimeSeries/Quantization/Series/Thms.lean)

## Checking

```sh
lake build --wfail \
  +Silmaril.Data.TimeSeries \
  +Silmaril.Data.TimeSeries.Examples \
  +Silmaril.Data.TimeSeries.Integration.Examples
make check CHECK_TARGETS="+Silmaril.Data.TimeSeries +Silmaril.Data.TimeSeries.Examples +Silmaril.Data.TimeSeries.Integration.Examples"
bash scripts/check-layout.sh
```

Component guides and example modules:

- [Datetime time series](time-series-datetime.md)
  ([Examples](../../../Silmaril/Data/TimeSeries/Datetime/Examples.lean))
- [Format timestamp profiles](time-series-timestamp-profiles.md)
  ([Examples](../../../Silmaril/Formats/TimeSeriesTimestamp/Examples.lean))
- [Datetime interoperability architecture](../numerics/datetime-architecture.md)
- [Grid examples](../../../Silmaril/Data/TimeSeries/Grid/Examples.lean)
  · [Relational encoding examples](../../../Silmaril/Data/TimeSeries/Relational/Encoding/Examples.lean)
