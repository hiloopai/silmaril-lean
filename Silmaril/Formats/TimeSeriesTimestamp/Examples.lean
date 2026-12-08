module

public import Silmaril.Formats.TimeSeriesTimestamp.Thms
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal
import all Init.Data.Nat.ToString
meta import Silmaril.Formats.TimeSeriesTimestamp.Defs

/-! # Concrete cross-format examples for time-series timestamp profiles

Demonstrates shared-instant correspondence across Parquet, Arrow / Feather V2,
Feather V1, and SQLite (both explicitly tagged `INTEGER` Unix seconds and
UTF-8 `ISO8601` text with mixed offsets), along with partiality, range,
alignment, wall-clock vs instant separation, non-affinity, SQL explicit order,
and relational table compatibility.
-/

@[expose] public section

namespace Silmaril.Formats.TimeSeriesTimestamp.Examples

open Silmaril.Numeric.Timestamp
open Silmaril.Formats.ColumnarTimestamp (LocalDateTime)
open Silmaril.Relational
open Silmaril.SQLite.Relational (Affinity SqlValue Text)

private def exceptEq {ε α : Type*} [DecidableEq ε] [DecidableEq α] :
    Except ε α → Except ε α → Bool
  | .ok a, .ok b => decide (a = b)
  | .error e₁, .error e₂ => decide (e₁ = e₂)
  | _, _ => false

private theorem eq_of_exceptEq {ε α : Type*} [DecidableEq ε] [DecidableEq α]
    {x y : Except ε α} (h : exceptEq x y = true) : x = y := by
  cases x <;> cases y <;> simp [exceptEq] at h ⊢ <;> exact h

/-! ## Shared concrete UTC instants -/

/-- `1969-12-31T23:59:59Z` (`-1` Unix second, before epoch). -/
def tBeforeEpoch : Instant := ⟨-1000000000⟩

/-- `2023-11-14T22:13:20Z` (`1700000000` Unix seconds). -/
def t2023 : Instant := ⟨1700000000000000000⟩

/-- `2024-01-15T12:30:00Z` (`1705321800` Unix seconds). -/
def t2024 : Instant := ⟨1705321800000000000⟩

/-- Concrete four-row sequence including a negative pre-epoch timestamp and a
repeated instant (order and multiplicity are preserved). -/
def sharedInstants : List Instant := [tBeforeEpoch, t2023, t2024, t2024]

/-- `2023-11-14T22:13:20.123456789Z` (nanosecond precision). -/
def tSubsecond : Instant := ⟨1700000000123456789⟩

/-- `10^10` Unix seconds (year 2286): fits in `INT64` seconds/millis/micros,
overflows `INT64` nanoseconds (`> 2^63 - 1`). -/
def tYear2286 : Instant := ⟨10000000000000000000⟩

/-! ## Five format representations of `sharedInstants` -/

/-- 1. Parquet `TIMESTAMP(MILLIS, isAdjustedToUTC = true)`. -/
def parquetMillisProfile : Parquet.Descriptor := Parquet.utc .millis

def parquetMillisCells : List (Option Int64) :=
  [some (-1000), some 1700000000000, some 1705321800000, some 1705321800000]

/-- 2. Arrow / Feather V2 `Timestamp(Microsecond, tz = "Europe/Paris")`. -/
def arrowParisMicrosProfile : Arrow.Metadata := Arrow.zoned .microsecond "Europe/Paris"

def arrowParisMicrosCells : List (Option Int64) :=
  [some (-1000000), some 1700000000000000, some 1705321800000000, some 1705321800000000]

/-- 3. Feather V1 `TimestampMetadata(unit = 0 [SECOND], timezone = "UTC")`. -/
def featherV1SecondsTemporal : FeatherV1.Temporal := .timestamp 0 "UTC"

def featherV1SecondsCells : List (Option FeatherV1.Scalar) :=
  [some (.int64 (-1)), some (.int64 1700000000),
   some (.int64 1705321800), some (.int64 1705321800)]

/-- 4. SQLite explicitly tagged `INTEGER` Unix seconds in an explicitly ordered result. -/
def sqliteUnixSecondsRows : ResultRows (SqlValue × Int) :=
  .ordered [(.integer (-1), 10), (.integer 1700000000, 20),
            (.integer 1705321800, 30), (.integer 1705321800, 31)]

/-- 5. SQLite explicitly tagged UTF-8 `ISO8601` text with mixed UTC and fixed
numeric offsets (`+01:00`, `-05:00`) denoting the exact same instants. -/
def sqliteIso8601Rows : ResultRows (SqlValue × Int) :=
  .ordered [
    (.text (Text.utf8 "1969-12-31T23:59:59Z"), 10),
    (.text (Text.utf8 "2023-11-14T22:13:20Z"), 20),
    (.text (Text.utf8 "2024-01-15T13:30:00+01:00"), 30),
    (.text (Text.utf8 "2024-01-15T07:30:00-05:00"), 31)
  ]

/-- All five format tables decode to the exact same ordered sequence of canonical
`Instant` values. -/
theorem shared_instant_correspondence :
    decodeColumn (Parquet.decodeCell parquetMillisProfile) parquetMillisCells =
      .ok sharedInstants ∧
    decodeColumn (Arrow.decodeCell .anyNonEmpty arrowParisMicrosProfile) arrowParisMicrosCells =
      .ok sharedInstants ∧
    decodeColumn (FeatherV1.decodeCell .utcOnly featherV1SecondsTemporal) featherV1SecondsCells =
      .ok sharedInstants ∧
    Sqlite.decodeOrderedColumn .unixSecondsInt64 Prod.fst sqliteUnixSecondsRows =
      .ok sharedInstants ∧
    Sqlite.decodeOrderedColumn (.iso8601Utf8Text .second) Prod.fst sqliteIso8601Rows =
      .ok sharedInstants := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [Sqlite.decodeOrderedColumn, Sqlite.requireOrdered, sqliteIso8601Rows,
    decodeColumn, decodeColumnAux, Sqlite.decodeCell_iso8601_utf8]
  exact eq_of_exceptEq (by decide +kernel)

/-- The `Option` decoders agree identically across all five format tables,
ready to pass directly to `Option`-based `Table → Series` adapters. -/
theorem shared_instant_correspondence_option :
    decodeColumn? (Parquet.decodeCell? parquetMillisProfile) parquetMillisCells =
      some sharedInstants ∧
    decodeColumn? (Arrow.decodeCell? .anyNonEmpty arrowParisMicrosProfile) arrowParisMicrosCells =
      some sharedInstants ∧
    decodeColumn? (FeatherV1.decodeCell? .utcOnly featherV1SecondsTemporal) featherV1SecondsCells =
      some sharedInstants ∧
    Sqlite.decodeOrderedColumn? .unixSecondsInt64 Prod.fst sqliteUnixSecondsRows =
      some sharedInstants ∧
    Sqlite.decodeOrderedColumn? (.iso8601Utf8Text .second) Prod.fst sqliteIso8601Rows =
      some sharedInstants := by
  have ⟨_, _, _, _, h5⟩ := shared_instant_correspondence
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [Sqlite.decodeOrderedColumn?, h5, Except.toOption]

/-! ## Sub-second precision, alignment, and range boundaries -/

/-- `tSubsecond` agrees across Parquet `nanos`, Arrow `nanosecond`, Feather V1
`timestamp 3 "UTC"`, and SQLite `iso8601Utf8Text .nanosecond`. -/
theorem subsecond_correspondence :
    Parquet.decodeCell (Parquet.utc .nanos) (some 1700000000123456789) = .ok tSubsecond ∧
    Arrow.decodeCell .utcOnly (Arrow.utc .nanosecond) (some 1700000000123456789) = .ok tSubsecond ∧
    FeatherV1.decodeCell .utcOnly (.timestamp 3 "UTC") (some (.int64 1700000000123456789)) =
      .ok tSubsecond ∧
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond)
        (.text (Text.utf8 "2023-11-14T22:13:20.123456789Z")) = .ok tSubsecond ∧
    Sqlite.encodeCell (.iso8601Utf8Text .nanosecond) tSubsecond =
      .ok (.text (Text.utf8 "2023-11-14T22:13:20.123456789Z")) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [Sqlite.decodeCell_iso8601_utf8]
    exact eq_of_exceptEq (by decide +kernel)
  · exact eq_of_exceptEq (by decide +kernel)

/-- Encoding a sub-second instant into coarser profiles fails with `.precisionLoss`. -/
theorem subsecond_precision_loss :
    Parquet.encodeCell (Parquet.utc .millis) tSubsecond = .error (.conversion .precisionLoss) ∧
    Parquet.encodeCell (Parquet.utc .micros) tSubsecond = .error (.conversion .precisionLoss) ∧
    Arrow.encodeCell .utcOnly (Arrow.utc .second) tSubsecond = .error (.conversion .precisionLoss) ∧
    Sqlite.encodeCell .unixSecondsInt64 tSubsecond = .error (.conversion .precisionLoss) ∧
    Sqlite.encodeCell (.iso8601Utf8Text .second) tSubsecond = .error (.conversion .precisionLoss) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `tYear2286` succeeds in coarser `INT64` profiles and overflows `INT64` nanoseconds. -/
theorem year2286_range_boundary :
    Parquet.encodeCell (Parquet.utc .millis) tYear2286 = .ok (some 10000000000000) ∧
    Sqlite.encodeCell .unixSecondsInt64 tYear2286 = .ok (.integer 10000000000) ∧
    Parquet.encodeCell (Parquet.utc .nanos) tYear2286 = .error (.conversion .outOfRange) ∧
    Arrow.encodeCell .utcOnly (Arrow.utc .nanosecond) tYear2286 =
      .error (.conversion .outOfRange) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Precision is checked before range: a misaligned out-of-range instant reports
`.precisionLoss`, not `.outOfRange`. -/
theorem precision_checked_before_range :
    Parquet.encodeCell (Parquet.utc .micros) ⟨10000000000000000000001⟩ =
      .error (.conversion .precisionLoss) := rfl

/-! ## Wall-clock vs instant separation, nulls, and timezone policies -/

/-- Wall-clock columns in Parquet, Arrow / Feather V2, Feather V1, and no-zone
SQLite text are rejected on the instant path; columnar wall-clock columns decode
on the separate `LocalReading` / `LocalDateTime` path. -/
theorem wall_clock_vs_instant_separation :
    Parquet.decodeCell (Parquet.localClock .nanos) (some (-1)) = .error .wallClockNotInstant ∧
    Parquet.encodeCell (Parquet.localClock .nanos) tBeforeEpoch = .error .wallClockNotInstant ∧
    Arrow.decodeCell .anyNonEmpty (Arrow.localClock .second) (some 0) =
      .error .wallClockNotInstant ∧
    Arrow.decodeCell .anyNonEmpty ⟨.second, some ""⟩ (some 0) = .error .wallClockNotInstant ∧
    FeatherV1.decodeCell .anyNonEmpty (.timestamp 0 "") (some (.int64 0)) =
      .error .wallClockNotInstant ∧
    Sqlite.decodeCell (.iso8601Utf8Text .second) (.text (Text.utf8 "2024-01-15T12:30:00")) =
      .error (.sqliteIso8601 .syntax) ∧
    Sqlite.decodeCell (.iso8601Utf8Text .second) (.text (Text.utf8 "2024-01-15T12:30:00-00:00")) =
      .error (.sqliteIso8601 .invalidOffset) ∧
    Parquet.decodeLocalDateTime (Parquet.localClock .nanos) (some (-1)) =
      .ok ⟨⟨1969, 12, 31⟩, ⟨86399999999999, by decide⟩⟩ ∧
    Parquet.decodeLocalCell (Parquet.utc .nanos) (some (-1)) = .error .instantNotWallClock := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Sqlite.decodeCell_iso8601_utf8]; exact eq_of_exceptEq (by decide +kernel)
  · rw [Sqlite.decodeCell_iso8601_utf8]; exact eq_of_exceptEq (by decide +kernel)
  · exact eq_of_exceptEq (by decide +kernel)

/-- Arrow `.utcOnly` rejects `"Europe/Paris"`, while `.anyNonEmpty` accepts it. -/
theorem arrow_timezone_policy_contrast :
    Arrow.decodeCell .utcOnly arrowParisMicrosProfile (some 1700000000000000) =
      .error (.unsupportedTimezone "Europe/Paris") ∧
    Arrow.decodeCell .anyNonEmpty arrowParisMicrosProfile (some 1700000000000000) =
      .ok t2023 :=
  ⟨rfl, rfl⟩

/-- Null cells fail cleanly with `.nullCell` across all formats. -/
theorem null_cell_handling :
    Parquet.decodeCell parquetMillisProfile none = .error .nullCell ∧
    Arrow.decodeCell .utcOnly (Arrow.utc .second) none = .error .nullCell ∧
    FeatherV1.decodeCell .utcOnly featherV1SecondsTemporal none = .error .nullCell ∧
    Sqlite.decodeCell .unixSecondsInt64 .null = .error .nullCell ∧
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond) .null = .error .nullCell :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Feather V1 physical columns matching `Feather.V1.Physical.TemporalExamples`:
a nullable UTC column reports the exact index of its null slot, while a naive
(empty-timezone) timestamp column is rejected as wall-clock and decodes as
`LocalReading`. -/
def featherAtColumn : Formats.Feather.V1.Physical.PhysicalColumn :=
  ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
    [some (.int64 (-1)), none, some (.int64 1700000000123456789)]⟩

def featherNaiveColumn : Formats.Feather.V1.Physical.PhysicalColumn :=
  ⟨"naive", .int64, .temporal (.timestamp 0 "")
    [some (.int64 0), some (.int64 86400), none]⟩

theorem featherV1_physical_column_examples :
    FeatherV1.decodePhysicalColumn .utcOnly featherAtColumn = .error (.row 1 .nullCell) ∧
    FeatherV1.decodePhysicalColumn .anyNonEmpty featherNaiveColumn =
      .error (.row 0 .wallClockNotInstant) ∧
    FeatherV1.decodeLocalCell (.timestamp 0 "") (some (.int64 86400)) =
      .ok ⟨86400000000000⟩ :=
  ⟨rfl, rfl, rfl⟩

/-! ## SQLite non-affinity and explicit SQL ordering -/

#guard Affinity.ofDeclaredType (some "TIMESTAMP") == .numeric
#guard Affinity.ofDeclaredType (some "DATETIME") == .numeric
#guard Affinity.ofDeclaredType (some "INTEGER") == .integer

/-- Unordered SQL bags and relations cannot silently become ordered time-series
timestamp columns; explicit ordering (`.ordered`) is required. -/
theorem sqlite_explicit_order_required :
    Sqlite.decodeOrderedColumn .unixSecondsInt64 Prod.fst
        (.bag (Multiset.ofList [(SqlValue.integer 1700000000, (10 : Int))])) =
      .error (.order .unorderedBag) ∧
    Sqlite.decodeOrderedColumn .unixSecondsInt64 Prod.fst
        (.relation ({(SqlValue.integer 1700000000, (10 : Int))} : Set _)) =
      .error (.order .unorderedRelation) :=
  ⟨rfl, rfl⟩

/-! ## Relational table and aligned-column compatibility -/

inductive SampleCol where
  | ts
  | reading
  deriving DecidableEq

inductive SampleKind where
  | parquetMillis
  | readingInt
  deriving DecidableEq

def sampleColKind : SampleCol → SampleKind
  | .ts => .parquetMillis
  | .reading => .readingInt

def sampleCell : SampleKind → Type
  | .parquetMillis => Option Int64
  | .readingInt => Int

def sampleRow (ts : Option Int64) (v : Int) : Relational.Row sampleColKind sampleCell
  | .ts => ts
  | .reading => v

def sampleTable : Relational.Table sampleColKind sampleCell :=
  [sampleRow (some (-1000)) 10,
   sampleRow (some 1700000000000) 20,
   sampleRow (some 1705321800000) 30,
   sampleRow (some 1705321800000) 31]

/-- Both row-oriented `Relational.Table` and column-oriented `AlignedColumns`
project the exact same canonical `Instant` list via the partial cell decoder. -/
theorem relational_table_and_aligned_columns_agree :
    decodeTableColumn sampleTable .ts (Parquet.decodeCell parquetMillisProfile) =
      .ok sharedInstants ∧
    decodeAlignedColumn (AlignedColumns.ofRows sampleTable) .ts
        (Parquet.decodeCell parquetMillisProfile) = .ok sharedInstants ∧
    decodeTableColumn? sampleTable .ts (Parquet.decodeCell? parquetMillisProfile) =
      some sharedInstants :=
  ⟨rfl, rfl, rfl⟩

/-- Additional SQLite edge cases: non-UTF-8 encoding, invalid UTF-8 bytes, leap
second 60, >9 fractional digits, and 4-digit UTC year overflow on encoding. -/
theorem sqlite_edge_cases :
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond)
        (.text ⟨.utf16le, ByteArray.mk #[0x32, 0x00]⟩) =
      .error (.sqliteTextEncoding .utf16le) ∧
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond)
        (.text ⟨.utf8, ByteArray.mk #[0xff]⟩) =
      .error .sqliteInvalidUtf8 ∧
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond)
        (.text (Text.utf8 "2016-12-31T23:59:60Z")) =
      .error (.sqliteIso8601 .invalidTime) ∧
    Sqlite.decodeCell (.iso8601Utf8Text .nanosecond)
        (.text (Text.utf8 "2023-11-14T22:13:20.0000000000Z")) =
      .error (.sqliteIso8601 .fractionPrecision) ∧
    Sqlite.encodeCell (.iso8601Utf8Text .second) ⟨400000000000000000000⟩ =
      .error (.iso8601YearOutOfRange 14645) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact eq_of_exceptEq (by decide +kernel)
  · rw [Sqlite.decodeCell_iso8601_utf8]; exact eq_of_exceptEq (by decide +kernel)
  · rw [Sqlite.decodeCell_iso8601_utf8]; exact eq_of_exceptEq (by decide +kernel)
  · exact eq_of_exceptEq (by decide +kernel)

/-- Unified `FormatProfile` round-trip on `t2023` across Parquet, Arrow / Feather V2,
Feather V1, and both SQLite profiles. -/
theorem unified_formatProfile_roundtrip :
    (FormatProfile.parquet parquetMillisProfile).encodeCell t2023 = .ok (some 1700000000000) ∧
    (FormatProfile.arrow .anyNonEmpty arrowParisMicrosProfile).encodeCell t2023 =
      .ok (some 1700000000000000) ∧
    (FormatProfile.featherV1 .utcOnly featherV1SecondsTemporal).encodeCell t2023 =
      .ok (some (.int64 1700000000)) ∧
    (FormatProfile.sqlite .unixSecondsInt64).encodeCell t2023 =
      .ok (.integer 1700000000) ∧
    (FormatProfile.sqlite (.iso8601Utf8Text .second)).encodeCell t2023 =
      .ok (.text (Text.utf8 "2023-11-14T22:13:20Z")) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [FormatProfile.encodeCell]
  exact eq_of_exceptEq (by decide +kernel)

/-- `FormatRelation` composition: lifting a concrete byte-to-table relation along
`decodeTableColumn` witnesses `decodedRelation` and stays inside `base`. -/
def sampleRelation : FormatRelation (Relational.Table sampleColKind sampleCell) :=
  fun _ table => table = sampleTable

theorem sampleRelation_decoded_witness :
    decodedRelation sampleRelation
      (fun t => decodeTableColumn t .ts (Parquet.decodeCell parquetMillisProfile))
      Silmaril.Formats.Bytes.empty sharedInstants :=
  decodedRelation_witness rfl relational_table_and_aligned_columns_agree.1

end Silmaril.Formats.TimeSeriesTimestamp.Examples
