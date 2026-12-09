module

public import Silmaril.Formats.Arrow.TimestampBatch.Defs
public import Silmaril.Formats.ColumnarTimestamp.Defs
public import Silmaril.Formats.DatetimeInterop.Defs
public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Formats.ISO8601.UTCText.Defs
public import Silmaril.Formats.Parquet.Timestamp.Defs
public import Silmaril.Semantics.Relational.FormatRelation.Defs
public import Silmaril.Semantics.Relational.Query.Result
public import Silmaril.Semantics.Relational.Scan.Defs
public import Silmaril.Semantics.SQLite.Relational.Affinity.Defs

/-! # Format-facing logical timestamp profiles for time-series tables

Logical timestamp cell profiles for Parquet, Arrow / Feather V2, Feather V1, and
SQLite tables. Every instant profile decodes admitted cells into the canonical
nominal Unix nanosecond coordinate `Instant := Ticks .utcInstant .nanosecond`
(identical to `DatetimeInterop.Nanoseconds`), preserving:

* partiality (null cells, invalid encodings, sub-unit misalignment, signed
  64-bit range overflow, calendar year range);
* the distinction between UTC instants (`Ticks .utcInstant .nanosecond`) and
  wall-clock / no-zone readings (`Ticks .localReading .nanosecond`);
* explicit semantic tagging for SQLite (never inferred from SQLite column
  affinity or implicit storage-class coercion);
* explicit row ordering for SQL query results (`ResultRows.ordered`).

Each profile exposes both `Except` and `Option` cell decoders so generic
`Table → Series` adapters can compose them directly on row or aligned-column
tables without duplicating format semantics.
-/

@[expose] public section

namespace Silmaril.Formats.TimeSeriesTimestamp

open Silmaril.Numeric.Timestamp
open Silmaril.Formats.ColumnarTimestamp (LocalDateTime)
open Silmaril.Relational
open Silmaril.SQLite.Relational (SqlValue StorageClass Text TextEncoding)

/-- Canonical nominal Unix instant coordinate, interoperable with
`DatetimeInterop.Nanoseconds` and `Numeric.Timestamp`. -/
abbrev Instant := Ticks .utcInstant .nanosecond

/-- Canonical local wall-clock coordinate on uniform 86,400-second days, kept
distinct from `Instant`. -/
abbrev LocalReading := Ticks .localReading .nanosecond

/-- Structured errors when decoding a format cell as a canonical `Instant`. -/
inductive DecodeError where
  /-- The cell is null (`none`, Arrow validity bit 0, Parquet null, or SQL NULL). -/
  | nullCell
  /-- The column represents a wall-clock / local reading (`isAdjustedToUTC = false`
  or absent/empty timezone) rather than a UTC instant. -/
  | wallClockNotInstant
  /-- The timezone annotation is not admitted by the selected timezone policy. -/
  | unsupportedTimezone (timezone : String)
  /-- Feather V1 temporal metadata is not a supported `TimestampMetadata` (`unit ≤ 3`). -/
  | invalidFeatherTemporal (temporal : Formats.Feather.V1.Category.Temporal)
  /-- Feather V1 timestamp cell did not carry an `INT64` fixed scalar. -/
  | unexpectedFeatherScalar (actual : Formats.Feather.V1.Fixed.Scalar)
  /-- SQLite cell had an actual storage class other than the tagged profile's class
  (no implicit SQLite affinity coercion is performed). -/
  | sqliteStorageClass (expected actual : StorageClass)
  /-- SQLite TEXT cell used a non-UTF-8 encoding under a UTF-8 text profile. -/
  | sqliteTextEncoding (actual : TextEncoding)
  /-- SQLite UTF-8 TEXT cell contained invalid UTF-8 bytes. -/
  | sqliteInvalidUtf8
  /-- SQLite UTF-8 TEXT cell failed the verified `ISO8601` known-offset parser
  (including missing offset / no-zone strings, `-00:00`, leap second 60, or >9 fractional digits). -/
  | sqliteIso8601 (cause : Formats.ISO8601.Error)
  deriving DecidableEq, Repr

/-- Structured errors when encoding a canonical `Instant` into a format cell. -/
inductive EncodeError where
  /-- Cannot encode a UTC instant into a wall-clock / local-reading column. -/
  | wallClockNotInstant
  /-- The target timezone annotation is not admitted by the selected policy. -/
  | unsupportedTimezone (timezone : String)
  /-- Feather V1 target temporal metadata is not a supported `TimestampMetadata`. -/
  | invalidFeatherTemporal (temporal : Formats.Feather.V1.Category.Temporal)
  /-- Exact unit rescaling (`precisionLoss`) or signed 64-bit range (`outOfRange`) failed.
  Precision is checked before range. -/
  | conversion (cause : ConversionError)
  /-- UTC civil year fell outside the 4-digit `ISO8601.UTCText` range `0000–9999`. -/
  | iso8601YearOutOfRange (year : Int)
  deriving DecidableEq, Repr

/-- Structured errors when decoding a columnar wall-clock cell as a `LocalReading`. -/
inductive LocalDecodeError where
  | nullCell
  /-- The column is UTC-instant annotated rather than a local wall-clock reading. -/
  | instantNotWallClock
  | invalidFeatherTemporal (temporal : Formats.Feather.V1.Category.Temporal)
  | unexpectedFeatherScalar (actual : Formats.Feather.V1.Fixed.Scalar)
  deriving DecidableEq, Repr

/-- Errors when an unordered SQL result collection is supplied where explicit row
order is required. -/
inductive OrderError where
  | unorderedRelation
  | unorderedBag
  deriving DecidableEq, Repr

/-- Policy controlling which nonempty Arrow / Feather timezone strings are admitted
as UTC instant columns. Both policies reject absent (`none`) and empty (`some ""`)
timezones as wall-clock readings. -/
inductive TimezonePolicy where
  /-- Arrow Columnar 1.5 semantics (`ColumnarTimestamp.Arrow.Metadata`): any
  nonempty timezone string selects a nominal Unix instant with the string kept as
  an opaque display annotation. -/
  | anyNonEmpty
  /-- Strict canonical UTC annotation (`some "UTC"`), matching
  `Arrow.TimestampStream.Ordered.supportedTimezone` restricted to instants. -/
  | utcOnly
  deriving DecidableEq, Repr

/-- Decode a column of cells in exact row order, reporting the 0-based index of
the first failing cell. -/
def decodeColumnAux {Cell : Type*} (decode : Cell → Except DecodeError Instant) :
    Nat → List Cell → Except (Nat × DecodeError) (List Instant)
  | _, [] => .ok []
  | idx, cell :: rest => do
    let instant ← (decode cell).mapError (idx, ·)
    let tail ← decodeColumnAux decode (idx + 1) rest
    return instant :: tail

/-- Decode an ordered list of cells using a fallible cell decoder, preserving
row count, row order, and repeated timestamps. -/
def decodeColumn {Cell : Type*} (decode : Cell → Except DecodeError Instant) (cells : List Cell) :
    Except (Nat × DecodeError) (List Instant) :=
  decodeColumnAux decode 0 cells

/-- Partial `Option` column decoder compatible with `Option`-based cell adapters. -/
def decodeColumn? {Cell : Type*} (decode : Cell → Option Instant) (cells : List Cell) :
    Option (List Instant) :=
  cells.mapM decode

/-! ## Parquet INT64 TIMESTAMP profile -/

namespace Parquet

/-- Reuse the checked Parquet `TIMESTAMP` descriptor (`ColumnarTimestamp.Parquet.Metadata`). -/
abbrev Descriptor := Formats.Parquet.Timestamp.Descriptor

/-- UTC-instant annotated Parquet descriptor at the given unit (`millis`, `micros`, `nanos`). -/
def utc (unit : ColumnarTimestamp.Parquet.TimeUnit) : Descriptor :=
  DatetimeInterop.metadata unit

/-- Wall-clock (non-UTC-adjusted) Parquet descriptor at the given unit. -/
def localClock (unit : ColumnarTimestamp.Parquet.TimeUnit) : Descriptor :=
  ⟨unit, false⟩

/-- Project the logical timestamp descriptor from a checked Parquet footer binding. -/
def ofBinding (binding : Formats.Parquet.Timestamp.Binding) : Descriptor :=
  binding.descriptor

/-- Decode one nullable Parquet INT64 timestamp cell to `Instant`.
Rejects wall-clock (`isAdjustedToUTC = false`) columns before inspecting nulls. -/
def decodeCell (descriptor : Descriptor) (cell : Option Int64) : Except DecodeError Instant :=
  if descriptor.isAdjustedToUTC then
    match cell with
    | none => .error .nullCell
    | some payload => .ok (DatetimeInterop.decode descriptor.unit payload)
  else
    .error .wallClockNotInstant

/-- Partial `Option` cell decoder for Parquet INT64 timestamp cells. -/
def decodeCell? (descriptor : Descriptor) (cell : Option Int64) : Option Instant :=
  (decodeCell descriptor cell).toOption

/-- Decode one already-typed Parquet leaf slot (`Option (Ticks descriptor.kind …)`)
into `Instant`. -/
def decodeTicks (descriptor : Descriptor)
    (cell : Option (Ticks descriptor.kind descriptor.unit.tickUnit)) :
    Except DecodeError Instant :=
  if descriptor.isAdjustedToUTC then
    match cell with
    | none => .error .nullCell
    | some ticks => .ok ⟨ticks.denote.ticks⟩
  else
    .error .wallClockNotInstant

/-- Partial `Option` decoder for typed Parquet leaf slots. -/
def decodeTicks? (descriptor : Descriptor)
    (cell : Option (Ticks descriptor.kind descriptor.unit.tickUnit)) : Option Instant :=
  (decodeTicks descriptor cell).toOption

/-- Encode a canonical `Instant` into a signed 64-bit Parquet payload under `descriptor`.
Checks UTC-adjusted metadata, then unit grid alignment (`precisionLoss`), then signed
64-bit bounds (`outOfRange`). -/
def encodeInt64 (descriptor : Descriptor) (instant : Instant) : Except EncodeError Int64 :=
  if descriptor.isAdjustedToUTC then
    (DatetimeInterop.encode descriptor.unit instant).mapError .conversion
  else
    .error .wallClockNotInstant

/-- Encode a canonical `Instant` into a present nullable Parquet cell (`some payload`). -/
def encodeCell (descriptor : Descriptor) (instant : Instant) :
    Except EncodeError (Option Int64) :=
  (encodeInt64 descriptor instant).map some

/-- Partial `Option` encoder for Parquet timestamp cells. -/
def encodeCell? (descriptor : Descriptor) (instant : Instant) : Option (Option Int64) :=
  (encodeCell descriptor instant).toOption

/-- Decode a wall-clock (`isAdjustedToUTC = false`) Parquet INT64 cell as a
`LocalReading`. Rejects UTC-adjusted columns to keep wall-clock and instant distinct. -/
def decodeLocalCell (descriptor : Descriptor) (cell : Option Int64) :
    Except LocalDecodeError LocalReading :=
  if descriptor.isAdjustedToUTC then
    .error .instantNotWallClock
  else
    match cell with
    | none => .error .nullCell
    | some payload => .ok (Ticks.ofInt64 .localReading descriptor.unit.tickUnit payload).denote

/-- Decode a wall-clock Parquet INT64 cell to a proleptic Gregorian `LocalDateTime`. -/
def decodeLocalDateTime (descriptor : Descriptor) (cell : Option Int64) :
    Except LocalDecodeError LocalDateTime :=
  (decodeLocalCell descriptor cell).map LocalDateTime.ofTicks

end Parquet

/-! ## Arrow / Feather V2 TIMESTAMP profile -/

namespace Arrow

/-- Reuse `ColumnarTimestamp.Arrow.Metadata` (shared by Arrow IPC V5 and Feather V2). -/
abbrev Metadata := ColumnarTimestamp.Arrow.Metadata

/-- Canonical UTC-annotated Arrow / Feather V2 timestamp metadata. -/
def utc (unit : TickUnit) : Metadata := ⟨unit, some "UTC"⟩

/-- Zoned Arrow / Feather V2 timestamp metadata. A nonempty timezone selects nominal
Unix instant semantics and retains `timezone` as an opaque display annotation. -/
def zoned (unit : TickUnit) (timezone : String) : Metadata := ⟨unit, some timezone⟩

/-- Unzoned / wall-clock Arrow / Feather V2 timestamp metadata (`timezone = none`). -/
def localClock (unit : TickUnit) : Metadata := ⟨unit, none⟩

/-- Validate that Arrow metadata represents an instant column under `policy`,
returning the retained nonempty timezone annotation. -/
def checkInstantMetadata (policy : TimezonePolicy) (metadata : Metadata) :
    Except DecodeError String :=
  match metadata.timezoneAnnotation with
  | none => .error .wallClockNotInstant
  | some tz =>
    match policy with
    | .anyNonEmpty => .ok tz
    | .utcOnly => if tz == "UTC" then .ok tz else .error (.unsupportedTimezone tz)

/-- Validate target Arrow metadata for encoding an `Instant` under `policy`. -/
def checkEncodeMetadata (policy : TimezonePolicy) (metadata : Metadata) :
    Except EncodeError String :=
  match metadata.timezoneAnnotation with
  | none => .error .wallClockNotInstant
  | some tz =>
    match policy with
    | .anyNonEmpty => .ok tz
    | .utcOnly => if tz == "UTC" then .ok tz else .error (.unsupportedTimezone tz)

/-- Decode one nullable Arrow / Feather V2 INT64 timestamp cell to `Instant`. -/
def decodeCell (policy : TimezonePolicy) (metadata : Metadata) (cell : Option Int64) :
    Except DecodeError Instant := do
  let _ ← checkInstantMetadata policy metadata
  match cell with
  | none => .error .nullCell
  | some payload => .ok (Ticks.ofInt64 .utcInstant metadata.unit payload).denote

/-- Partial `Option` cell decoder for Arrow / Feather V2 timestamp cells. -/
def decodeCell? (policy : TimezonePolicy) (metadata : Metadata) (cell : Option Int64) :
    Option Instant :=
  (decodeCell policy metadata cell).toOption

/-- Decode one slot from a checked `Arrow.TimestampBatch.Column binding` into `Instant`. -/
def decodeBindingCell (policy : TimezonePolicy) (binding : Formats.Arrow.TimestampBatch.Binding)
    (cell : Option (Formats.Arrow.TimestampBatch.Value binding)) :
    Except DecodeError Instant := do
  let _ ← checkInstantMetadata policy binding.metadata
  match cell with
  | none => .error .nullCell
  | some ticks => .ok ⟨ticks.denote.ticks⟩

/-- Partial `Option` decoder for checked `Arrow.TimestampBatch` slots. -/
def decodeBindingCell? (policy : TimezonePolicy) (binding : Formats.Arrow.TimestampBatch.Binding)
    (cell : Option (Formats.Arrow.TimestampBatch.Value binding)) : Option Instant :=
  (decodeBindingCell policy binding cell).toOption

/-- Encode a canonical `Instant` into a signed 64-bit Arrow / Feather V2 payload.
Checks timezone policy, then unit grid alignment (`precisionLoss`), then INT64 bounds (`outOfRange`). -/
def encodeInt64 (policy : TimezonePolicy) (metadata : Metadata) (instant : Instant) :
    Except EncodeError Int64 := do
  let _ ← checkEncodeMetadata policy metadata
  (instant.toInt64 metadata.unit).mapError .conversion

/-- Encode a canonical `Instant` into a present nullable Arrow / Feather V2 cell. -/
def encodeCell (policy : TimezonePolicy) (metadata : Metadata) (instant : Instant) :
    Except EncodeError (Option Int64) :=
  (encodeInt64 policy metadata instant).map some

/-- Partial `Option` encoder for Arrow / Feather V2 timestamp cells. -/
def encodeCell? (policy : TimezonePolicy) (metadata : Metadata) (instant : Instant) :
    Option (Option Int64) :=
  (encodeCell policy metadata instant).toOption

/-- Decode an unzoned / wall-clock Arrow / Feather V2 cell as a `LocalReading`.
Rejects zoned (instant) columns. -/
def decodeLocalCell (metadata : Metadata) (cell : Option Int64) :
    Except LocalDecodeError LocalReading :=
  if metadata.timezoneAnnotation.isSome then
    .error .instantNotWallClock
  else
    match cell with
    | none => .error .nullCell
    | some payload => .ok (Ticks.ofInt64 .localReading metadata.unit payload).denote

/-- Decode a wall-clock Arrow / Feather V2 cell to a proleptic Gregorian `LocalDateTime`. -/
def decodeLocalDateTime (metadata : Metadata) (cell : Option Int64) :
    Except LocalDecodeError LocalDateTime :=
  (decodeLocalCell metadata cell).map LocalDateTime.ofTicks

end Arrow

/-! ## Feather V1 TIMESTAMP profile -/

namespace FeatherV1

open Formats.Feather.V1

abbrev Temporal := Category.Temporal
abbrev Scalar := Fixed.Scalar

/-- Map Feather V1 `TimeUnit` codes (`0=SECOND`, `1=MILLISECOND`, `2=MICROSECOND`,
`3=NANOSECOND`) to `Numeric.Timestamp.TickUnit`. -/
def tickUnit? : Nat → Option TickUnit
  | 0 => some .second
  | 1 => some .millisecond
  | 2 => some .microsecond
  | 3 => some .nanosecond
  | _ => none

/-- Lift Feather V1 `TimestampMetadata` to `ColumnarTimestamp.Arrow.Metadata`.
An empty timezone string (`""`, as `feather.cc` reads an absent timezone) becomes
`none` (wall-clock semantics). `.date`, `.time`, and out-of-range units are rejected. -/
def toArrowMetadata (temporal : Temporal) : Except DecodeError Arrow.Metadata :=
  match temporal with
  | .timestamp unitCode tz =>
    match tickUnit? unitCode with
    | some unit => .ok ⟨unit, if tz == "" then none else some tz⟩
    | none => .error (.invalidFeatherTemporal temporal)
  | .date | .time _ => .error (.invalidFeatherTemporal temporal)

/-- Lift Feather V1 `TimestampMetadata` on the encoding path. -/
def toEncodeArrowMetadata (temporal : Temporal) : Except EncodeError Arrow.Metadata :=
  match temporal with
  | .timestamp unitCode tz =>
    match tickUnit? unitCode with
    | some unit => .ok ⟨unit, if tz == "" then none else some tz⟩
    | none => .error (.invalidFeatherTemporal temporal)
  | .date | .time _ => .error (.invalidFeatherTemporal temporal)

/-- Decode one nullable Feather V1 physical scalar cell under `temporal` to `Instant`. -/
def decodeCell (policy : TimezonePolicy) (temporal : Temporal) (cell : Option Scalar) :
    Except DecodeError Instant := do
  let metadata ← toArrowMetadata temporal
  let _ ← Arrow.checkInstantMetadata policy metadata
  match cell with
  | none => .error .nullCell
  | some (.int64 payload) => .ok (Ticks.ofInt64 .utcInstant metadata.unit payload).denote
  | some other => .error (.unexpectedFeatherScalar other)

/-- Partial `Option` cell decoder for Feather V1 physical timestamp cells. -/
def decodeCell? (policy : TimezonePolicy) (temporal : Temporal) (cell : Option Scalar) :
    Option Instant :=
  (decodeCell policy temporal cell).toOption

/-- Encode a canonical `Instant` into a present Feather V1 `INT64` scalar cell. -/
def encodeCell (policy : TimezonePolicy) (temporal : Temporal) (instant : Instant) :
    Except EncodeError (Option Scalar) := do
  let metadata ← toEncodeArrowMetadata temporal
  let payload ← Arrow.encodeInt64 policy metadata instant
  return some (.int64 payload)

/-- Partial `Option` encoder for Feather V1 physical timestamp cells. -/
def encodeCell? (policy : TimezonePolicy) (temporal : Temporal) (instant : Instant) :
    Option (Option Scalar) :=
  (encodeCell policy temporal instant).toOption

/-- Decode a wall-clock Feather V1 physical timestamp cell (`timezone = ""`) as a
`LocalReading`. Rejects zoned timestamp columns, non-timestamp temporal kinds, and
non-`INT64` scalars. -/
def decodeLocalCell (temporal : Temporal) (cell : Option Scalar) :
    Except LocalDecodeError LocalReading :=
  match temporal with
  | .timestamp unitCode tz =>
    match tickUnit? unitCode with
    | none => .error (.invalidFeatherTemporal temporal)
    | some unit =>
      if tz != "" then .error .instantNotWallClock
      else
        match cell with
        | none => .error .nullCell
        | some (.int64 payload) => .ok (Ticks.ofInt64 .localReading unit payload).denote
        | some other => .error (.unexpectedFeatherScalar other)
  | .date | .time _ => .error (.invalidFeatherTemporal temporal)

/-- Decode a wall-clock Feather V1 physical timestamp cell to `LocalDateTime`. -/
def decodeLocalDateTime (temporal : Temporal) (cell : Option Scalar) :
    Except LocalDecodeError LocalDateTime :=
  (decodeLocalCell temporal cell).map LocalDateTime.ofTicks

/-- Errors when projecting an entire `Feather.V1.Physical.PhysicalColumn` as a
timestamp column. -/
inductive PhysicalColumnError where
  /-- The physical column is not a `.temporal` column (e.g. plain fixed, variable, or category). -/
  | notTemporalColumn
  /-- The physical column's stored `ValueType` is not `INT64`. -/
  | notInt64Column (actual : Formats.Feather.V1.ValueType)
  /-- Row-level decode error at the 0-based row index. -/
  | row (index : Nat) (cause : DecodeError)
  deriving DecidableEq, Repr

/-- Project a checked `Feather.V1.Physical.PhysicalColumn` into ordered `Instant` values. -/
def decodePhysicalColumn (policy : TimezonePolicy) (column : Physical.PhysicalColumn) :
    Except PhysicalColumnError (List Instant) :=
  match column.cells with
  | .temporal temporal rawCells =>
    if column.type = .int64 then
      (decodeColumn (decodeCell policy temporal) rawCells).mapError fun (i, err) => .row i err
    else
      .error (.notInt64Column column.type)
  | .fixed _ | .variable _ | .category _ _ _ => .error .notTemporalColumn

end FeatherV1

/-! ## SQLite explicitly tagged timestamp profiles and explicit SQL ordering -/

namespace Sqlite

/-- Explicitly tagged SQLite timestamp representation profiles.

SQLite has no built-in timestamp storage class; a column's timestamp meaning is
never inferred from SQLite `Affinity` or `ColumnType`. Callers must explicitly
tag the column with one of these profiles, and decoding checks actual `SqlValue`
storage classes without applying SQLite affinity coercion. -/
inductive Profile where
  /-- Explicitly tagged 64-bit signed `INTEGER` Unix seconds (nominal UTC epoch). -/
  | unixSecondsInt64
  /-- Explicitly tagged UTF-8 `TEXT` in the verified `Formats.ISO8601` known-offset
  profile (`YYYY-MM-DDTHH:MM:SS[.fff...]Z` or `±HH:MM`, rejecting no-zone local
  strings, `-00:00`, leap second 60, and >9 fractional digits). Encoding formats
  via `ISO8601.UTCText.format` at `encodeUnit` (default `.nanosecond`). -/
  | iso8601Utf8Text (encodeUnit : TickUnit := .nanosecond)
  deriving DecidableEq

/-- Decode one observed SQLite `SqlValue` under an explicit `Profile`.
Checks actual storage class directly without applying `Affinity.apply`. -/
def decodeCell (profile : Profile) (cell : SqlValue) : Except DecodeError Instant :=
  match cell with
  | .null => .error .nullCell
  | value =>
    match profile with
    | .unixSecondsInt64 =>
      match value with
      | .integer payload => .ok (Ticks.ofInt64 .utcInstant .second payload).denote
      | other => .error (.sqliteStorageClass .integer other.storageClass)
    | .iso8601Utf8Text _ =>
      match value with
      | .text t =>
        if t.encoding ≠ .utf8 then
          .error (.sqliteTextEncoding t.encoding)
        else
          match String.fromUTF8? t.bytes with
          | none => .error .sqliteInvalidUtf8
          | some text =>
            match Formats.ISO8601.parse text with
            | .error err => .error (.sqliteIso8601 err)
            | .ok dt => .ok dt.utcTicks
      | other => .error (.sqliteStorageClass .text other.storageClass)

/-- Partial `Option` cell decoder for SQLite `SqlValue` cells. -/
def decodeCell? (profile : Profile) (cell : SqlValue) : Option Instant :=
  (decodeCell profile cell).toOption

/-- Encode a canonical `Instant` into a SQLite `SqlValue` under an explicit `Profile`.
For `.unixSecondsInt64`, checks whole-second alignment before INT64 bounds.
For `.iso8601Utf8Text unit`, checks `unit` grid alignment before 4-digit UTC year range. -/
def encodeCell (profile : Profile) (instant : Instant) : Except EncodeError SqlValue :=
  match profile with
  | .unixSecondsInt64 =>
    (instant.toInt64 .second).map SqlValue.integer |>.mapError .conversion
  | .iso8601Utf8Text unit =>
    match instant.rescale unit with
    | none => .error (.conversion .precisionLoss)
    | some ticks =>
      match Formats.ISO8601.UTCText.format ticks with
      | .error (.yearOutOfRange year) => .error (.iso8601YearOutOfRange year)
      | .ok text => .ok (.text (Text.utf8 text))

/-- Partial `Option` encoder for SQLite `SqlValue` cells. -/
def encodeCell? (profile : Profile) (instant : Instant) : Option SqlValue :=
  (encodeCell profile instant).toOption

/-- Require an explicitly ordered SQL result collection (`ResultRows.ordered`),
rejecting unordered relations (sets) and bags (multisets). -/
def requireOrdered {Row : Type*} : ResultRows Row → Except OrderError (List Row)
  | .ordered rows => .ok rows
  | .bag _ => .error .unorderedBag
  | .relation _ => .error .unorderedRelation

/-- Partial `Option` ordering gate for SQL `ResultRows`. -/
def requireOrdered? {Row : Type*} (rows : ResultRows Row) : Option (List Row) :=
  (requireOrdered rows).toOption

/-- Errors when extracting an ordered instant column from a SQL `ResultRows` collection. -/
inductive OrderedDecodeError where
  | order (cause : OrderError)
  | row (index : Nat) (cause : DecodeError)
  deriving DecidableEq, Repr

/-- Extract an ordered column of `Instant` values from a SQL `ResultRows` collection.
Requires explicit ordering (`.ordered`) and preserves row count, order, and repeated
timestamps. -/
def decodeOrderedColumn {Row : Type*} (profile : Profile) (extract : Row → SqlValue)
    (rows : ResultRows Row) : Except OrderedDecodeError (List Instant) :=
  match requireOrdered rows with
  | .error err => .error (.order err)
  | .ok ordered =>
    (decodeColumn (fun row => decodeCell profile (extract row)) ordered).mapError
      fun (i, err) => .row i err

/-- Partial `Option` ordered-column decoder for SQL `ResultRows`. -/
def decodeOrderedColumn? {Row : Type*} (profile : Profile) (extract : Row → SqlValue)
    (rows : ResultRows Row) : Option (List Instant) :=
  (decodeOrderedColumn profile extract rows).toOption

end Sqlite

/-! ## Unified format profile and relational table / `FormatRelation` adapters -/

/-- Tagged union of the supported format-facing logical timestamp profiles. -/
inductive FormatProfile where
  | parquet (descriptor : Parquet.Descriptor)
  | arrow (policy : TimezonePolicy) (metadata : Arrow.Metadata)
  | featherV1 (policy : TimezonePolicy) (temporal : FeatherV1.Temporal)
  | sqlite (profile : Sqlite.Profile)

namespace FormatProfile

/-- The logical cell type observed by each format profile. -/
def Cell : FormatProfile → Type
  | .parquet _ => Option Int64
  | .arrow _ _ => Option Int64
  | .featherV1 _ _ => Option FeatherV1.Scalar
  | .sqlite _ => SqlValue

/-- Uniform fallible cell decoder into `Instant`. -/
def decodeCell : (profile : FormatProfile) → profile.Cell → Except DecodeError Instant
  | .parquet descriptor, cell => Parquet.decodeCell descriptor cell
  | .arrow policy metadata, cell => Arrow.decodeCell policy metadata cell
  | .featherV1 policy temporal, cell => FeatherV1.decodeCell policy temporal cell
  | .sqlite profile, cell => Sqlite.decodeCell profile cell

/-- Uniform partial `Option` cell decoder into `Instant`. -/
def decodeCell? (profile : FormatProfile) (cell : profile.Cell) : Option Instant :=
  (profile.decodeCell cell).toOption

/-- Uniform exact cell encoder from `Instant`. -/
def encodeCell : (profile : FormatProfile) → Instant → Except EncodeError profile.Cell
  | .parquet descriptor, instant => Parquet.encodeCell descriptor instant
  | .arrow policy metadata, instant => Arrow.encodeCell policy metadata instant
  | .featherV1 policy temporal, instant => FeatherV1.encodeCell policy temporal instant
  | .sqlite profile, instant => Sqlite.encodeCell profile instant

/-- Uniform partial `Option` cell encoder from `Instant`. -/
def encodeCell? (profile : FormatProfile) (instant : Instant) : Option profile.Cell :=
  (profile.encodeCell instant).toOption

end FormatProfile

/-- Decode a selected timestamp column from a typed `Relational.Table`, preserving
row count and row order. -/
def decodeTableColumn {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Except DecodeError Instant) :
    Except (Nat × DecodeError) (List Instant) :=
  decodeColumn (fun row => decode (row timeCol)) table

/-- Partial `Option` timestamp-column decoder on `Relational.Table`. -/
def decodeTableColumn? {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Option Instant) : Option (List Instant) :=
  decodeColumn? (fun row => decode (row timeCol)) table

/-- Decode a selected timestamp column from `Relational.AlignedColumns`, preserving
row count and row order. -/
def decodeAlignedColumn {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (columns : Relational.AlignedColumns kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Except DecodeError Instant) :
    Except (Nat × DecodeError) (List Instant) :=
  decodeColumn decode (columns.values timeCol)

/-- Partial `Option` timestamp-column decoder on `Relational.AlignedColumns`. -/
def decodeAlignedColumn? {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (columns : Relational.AlignedColumns kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Option Instant) : Option (List Instant) :=
  decodeColumn? decode (columns.values timeCol)

/-- Restrict a byte-to-table `FormatRelation` to tables admitted by a checked
logical decoder. -/
def admittedRelation {Table : Type*} {Error Target : Type*}
    (base : FormatRelation Table) (decode : Table → Except Error Target) :
    FormatRelation Table :=
  fun bytes table => base bytes table ∧ (decode table).isOk = true

/-- Push forward a byte-to-table `FormatRelation` along a checked logical decoder,
relating source bytes directly to decoded targets. -/
def decodedRelation {Table : Type*} {Error Target : Type*}
    (base : FormatRelation Table) (decode : Table → Except Error Target) :
    FormatRelation Target :=
  fun bytes target => ∃ source, base bytes source ∧ decode source = .ok target

/-- The `FormatObject` morphism induced by a checked decoder on a byte-to-table
relation. -/
def decodeHom.{u} {Table Error Target : Type u}
    (base : FormatRelation Table) (decode : Table → Except Error Target) :
    FormatObject.Hom ⟨Table, base⟩ ⟨Except Error Target, FormatRelation.image decode base⟩ :=
  FormatRelation.imageHom decode base

end Silmaril.Formats.TimeSeriesTimestamp
