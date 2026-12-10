# Format-facing logical timestamp profiles for time-series tables

`Silmaril.Formats.TimeSeriesTimestamp` defines checked logical timestamp cell
profiles for **Parquet**, **Arrow / Feather V2**, **Feather V1**, and **SQLite**
tables, decoding admitted cells to the canonical nominal Unix nanosecond
coordinate:

* `Instant := Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond`
  (definitionally identical to `Silmaril.Formats.DatetimeInterop.Nanoseconds`),
* `LocalReading := Silmaril.Numeric.Timestamp.Ticks .localReading .nanosecond`
  for wall-clock / no-zone columnar readings kept strictly separate from instants.

The topic lives in the `Formats` region and reuses existing types and laws from
`Numeric.Timestamp`, `Formats.ColumnarTimestamp`, `Formats.DatetimeInterop`,
`Formats.Parquet.Timestamp`, `Formats.Arrow.TimestampBatch`,
`Formats.Feather.V1.Physical`, `Formats.ISO8601`, `Formats.ISO8601.UTCText`,
`Semantics.SQLite.Relational`, and `Semantics.Relational` (`Table`,
`AlignedColumns`, `ResultRows`, `FormatRelation`). It operates at the logical
format/semantic layer rather than introducing new byte codecs.

## Supported format profiles

| Format | Profile / Descriptor | Cell Type | Admitted Instant Semantics | Rejected / Separate Cases |
| --- | --- | --- | --- | --- |
| **Parquet** | `Parquet.Timestamp.Descriptor` (`ColumnarTimestamp.Parquet.Metadata`) | `Option Int64` (or typed `Ticks`) | `isAdjustedToUTC = true` at `.millis`, `.micros`, or `.nanos` via `DatetimeInterop.{decode,encode}` | `isAdjustedToUTC = false` rejected as `.wallClockNotInstant` (decoded separately via `decodeLocalCell` / `decodeLocalDateTime`); `none` → `.nullCell`; encoding checks grid alignment (`.precisionLoss`) before signed 64-bit bounds (`.outOfRange`) |
| **Arrow / Feather V2** | `TimezonePolicy` + `ColumnarTimestamp.Arrow.Metadata` (also `Arrow.TimestampBatch.Binding`) | `Option Int64` (or `TimestampBatch.Value`) | `second`, `millisecond`, `microsecond`, `nanosecond` with nonempty timezone annotation under `.anyNonEmpty` (Arrow Columnar 1.5 display-zone semantics) or exact `some "UTC"` under `.utcOnly` | `timezone = none` or `some ""` rejected as `.wallClockNotInstant` (decoded separately via `decodeLocalCell`); non-`"UTC"` zone rejected under `.utcOnly` as `.unsupportedTimezone`; `none` cell → `.nullCell`; exact unit/range checks on encode |
| **Feather V1** | `TimezonePolicy` + `Feather.V1.Category.Temporal` (and `Physical.PhysicalColumn`) | `Option Feather.V1.Fixed.Scalar` | `.timestamp unitCode tz` (`0..3` → `s/ms/μs/ns`) lifted to `ColumnarTimestamp.Arrow.Metadata`, with `INT64` scalar cells | `.date`, `.time _`, or `unitCode > 3` → `.invalidFeatherTemporal`; `tz = ""` → `.wallClockNotInstant` (decoded separately via `decodeLocalCell`); non-`INT64` scalar → `.unexpectedFeatherScalar`; `none` → `.nullCell` |
| **SQLite (Unix seconds)** | `Sqlite.Profile.unixSecondsInt64` (explicitly tagged) | `SQLite.Relational.SqlValue` | Actual `SqlValue.integer` cells interpreted as signed 64-bit nominal UTC Unix seconds | Never inferred from SQLite `Affinity` or declared type; non-`INTEGER` cells rejected with `.sqliteStorageClass .integer actual` without affinity coercion; `.null` → `.nullCell`; encoding checks whole-second alignment before `INT64` bounds |
| **SQLite (ISO 8601 UTF-8 text)** | `Sqlite.Profile.iso8601Utf8Text encodeUnit` (explicitly tagged) | `SQLite.Relational.SqlValue` | Actual UTF-8 `SqlValue.text` cells parsed by `Formats.ISO8601.parse` (explicit known offset `Z` or `±HH:MM`, up to 9 fractional digits) and normalized to `OffsetDateTime.utcTicks`; encoded via `ISO8601.UTCText.format` | No-zone local text, `-00:00`, leap second `60`, and `>9` fraction digits rejected as `.sqliteIso8601`; non-`TEXT` → `.sqliteStorageClass`; UTF-16 → `.sqliteTextEncoding`; invalid UTF-8 → `.sqliteInvalidUtf8`; encoding outside years `0000–9999` → `.iso8601YearOutOfRange` |

## Wall-clock vs instant and explicit SQL ordering

1. **Wall-clock readings never silently become instants.** Parquet columns with
   `isAdjustedToUTC = false`, Arrow / Feather V2 columns with `timezone = none`
   or `some ""`, Feather V1 columns with `timezone = ""`, and SQLite text without
   an explicit offset are all rejected by `decodeCell` and `encodeCell`. For
   columnar wall-clock data, `decodeLocalCell` and `decodeLocalDateTime` provide
   the separate `LocalReading` / `ColumnarTimestamp.LocalDateTime` path and
   reject UTC-instant columns with `.instantNotWallClock`.
2. **SQLite timestamp meaning is never inferred from affinity.** SQLite maps
   `"TIMESTAMP"` and `"DATETIME"` to `Affinity.numeric` and `"INTEGER"` to
   `Affinity.integer`, and `Affinity.integer.apply` coerces numeric text such as
   `"1700000000"` to `.integer 1700000000`. `Sqlite.decodeCell` requires an
   explicit `Sqlite.Profile` tag and checks actual `SqlValue` storage classes
   directly (`affinity_integer_coerces_but_profile_rejects`).
3. **SQL queries require explicit row order.** `Sqlite.requireOrdered` and
   `Sqlite.decodeOrderedColumn` accept `Silmaril.Relational.ResultRows.ordered`
   and reject `ResultRows.bag` (`.unorderedBag`) and `ResultRows.relation`
   (`.unorderedRelation`), preserving row count, order, and repeated timestamps.

## Composing with generic `Table → Series` adapters and `FormatRelation`

Every format namespace and the unified `FormatProfile` exposes both:

* `decodeCell : Cell → Except DecodeError Instant` (structured diagnostics), and
* `decodeCell? : Cell → Option Instant` (partial function for `Option`-based adapters),

together with exact encoders (`encodeCell`, `encodeCell?`) and order-preserving
column/table helpers (`decodeColumn`, `decodeColumn?`, `decodeTableColumn`,
`decodeAlignedColumn`) that satisfy `decodeAlignedColumn_ofRows` (mirroring
`Silmaril.Data.TimeSeries.Series.ofAlignedColumns_ofRows`). For byte-level
format relations (`Silmaril.Relational.FormatRelation`), `admittedRelation`,
`decodedRelation`, and `decodeHom` lift any byte-to-table relation along a
checked logical decoder without modifying the underlying wire codecs.

## Modules, proofs, and checks

* Definitions: [`Silmaril/Formats/TimeSeriesTimestamp/Defs.lean`](../../../Silmaril/Formats/TimeSeriesTimestamp/Defs.lean)
* Theorem header: [`Silmaril/Formats/TimeSeriesTimestamp/Thms.lean`](../../../Silmaril/Formats/TimeSeriesTimestamp/Thms.lean)
* Proofs: [`Silmaril/Proofs/Formats/TimeSeriesTimestamp/Contracts.lean`](../../../Silmaril/Proofs/Formats/TimeSeriesTimestamp/Contracts.lean)
* Concrete examples: [`Silmaril/Formats/TimeSeriesTimestamp/Examples.lean`](../../../Silmaril/Formats/TimeSeriesTimestamp/Examples.lean)

`Examples.lean` proves a concrete shared-instant correspondence across all five
representations (Parquet `millis`, Arrow / Feather V2 `microsecond` with
`"Europe/Paris"`, Feather V1 `second` with `"UTC"`, SQLite `unixSecondsInt64`,
and SQLite `iso8601Utf8Text` with mixed `Z`, `+01:00`, and `-05:00` offsets),
along with sub-second nanosecond precision, `precisionLoss` vs `outOfRange`
precedence, wall-clock separation, null handling, Feather V1 physical columns,
SQLite non-affinity, SQL ordering rejection, and `FormatRelation` composition.

```sh
lake build --wfail +Silmaril.Formats.TimeSeriesTimestamp.Thms +Silmaril.Formats.TimeSeriesTimestamp.Examples
make check CHECK_TARGETS='+Silmaril.Formats.TimeSeriesTimestamp.Thms +Silmaril.Formats.TimeSeriesTimestamp.Examples'
bash scripts/check-layout.sh
```

## Limitations

* **Nominal Unix coordinate only:** `Instant` is nominal Unix nanoseconds on
  uniform 86,400-second days (`Ticks .utcInstant .nanosecond`). Physical TAI
  instants, leap-second schedules, and tzdb zone-rule resolution belong to
  `Numeric.UnixClock`, `Numeric.TimeZone`, and `Formats.TZif`.
* **Logical profile boundary:** Wire framing, page compression, footer parsing,
  and B-tree record decoding are owned by the existing `Formats.Parquet`,
  `Formats.Arrow`, `Formats.Feather`, and `Formats.Sqlite` codecs.
* **SQLite representations outside this profile:** Julian-day `REAL` values,
  floating-point Unix seconds, naive/local SQLite datetime strings, and
  SQLite `date()`/`datetime()` modifier pipelines (`Formats.Sqlite.DateTime`)
  are not admitted as exact instant profiles here.
* **Non-timestamp columnar temporal types:** Parquet `DATE` / legacy `INT96`
  and Feather V1 `DateMetadata` / `TimeMetadata` remain handled by
  `Formats.DateInterop`, `Formats.Parquet.Int96`, and `Formats.Feather.V1`.
