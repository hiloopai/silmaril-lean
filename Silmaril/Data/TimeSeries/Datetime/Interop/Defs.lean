module

public import Silmaril.Data.TimeSeries.Datetime.Defs
public import Silmaril.Formats.DatetimeInterop.Defs
public import Silmaril.Numeric.UnixClock.Defs
public import Silmaril.Numeric.UnixInterop.Defs

/-! # Thin interchange bridge between `Data.TimeSeries.Datetime` and `Formats.DatetimeInterop`

Lifts scalar timestamp projections from `Formats.DatetimeInterop` (RFC 3339, CBOR,
MessagePack, HTTP-date, Mail-date) into `Series n (Ticks .utcInstant .nanosecond) Value`
and connects `epochSeconds` / `unitSeconds` to `UnixClock.unixSeconds` and
`UnixInterop.tickSeconds`.

Table- and cell-level Parquet, Feather, and SQLite profiles are handled separately.
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries.Datetime.Interop

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds Projection)
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)
open Silmaril.Numeric.Timestamp (ConversionError)

variable {n : Nat} {α : Type} {Value : Type*}

/-- Drop retained source evidence to obtain a nominal Unix nanosecond series.
    Keep the original `Projection` series when spelling, offset markers, or source
    precision must be preserved. -/
def ofProjections (s : Series n (Projection α) Value) : Series n Nanoseconds Value :=
  s.mapTime Projection.ticks

/-- Encode a nominal Unix nanosecond series into checked signed 64-bit payloads under
    `Formats.DatetimeInterop.encode`, failing on the first alignment or range error. -/
def toInteropInt64 (unit : TimeUnit) (s : Series n Nanoseconds Value) :
    Except ConversionError (Series n Int64 Value) :=
  (traverseFinExcept (fun i => Formats.DatetimeInterop.encode unit (s.timestamps i))).map
    (fun payloads => Series.ofColumns payloads s.values)

/-- Decode a signed 64-bit payload series under `Formats.DatetimeInterop.decode` to
    unbounded nominal Unix nanosecond ticks. -/
def ofInteropInt64 (unit : TimeUnit) (s : Series n Int64 Value) : Series n Nanoseconds Value :=
  s.mapTime (Formats.DatetimeInterop.decode unit)

end Silmaril.Data.TimeSeries.Datetime.Interop
