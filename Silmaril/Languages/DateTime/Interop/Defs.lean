module

public import Silmaril.Languages.DateTime.Rust.Defs
public import Silmaril.Languages.DateTime.Chrono.Defs
public import Silmaril.Languages.DateTime.Jiff.Defs
public import Silmaril.Languages.DateTime.CPosix.Defs
public import Silmaril.Languages.DateTime.Cpp.Defs
public import Silmaril.Languages.DateTime.Python.Defs
public import Silmaril.Languages.DateTime.Go.Defs
public import Silmaril.Formats.ColumnarTimestamp.Defs
public import Silmaril.Formats.DateInterop.Defs
public import Silmaril.Numeric.UnixProfiles.Integration.Defs

/-! Interoperability on the nominal Unix coordinate and an explicit clock observation boundary. -/

@[expose] public section

namespace Silmaril.Languages.DateTime

open Numeric.Timestamp Numeric.UnixRepresentation Numeric.UnixClock
open Numeric.UnixProfiles
open Formats.ColumnarTimestamp
open Formats.DateInterop

/-- An exact reading in nanoseconds of the selected idealized Linux realtime convention.
    Host sampling, leap configuration and quantization are external assumptions. -/
def ObservesLinuxWall (schedule : Schedule) {domain : Set ℝ} (physical : domain)
    (value : UnixNanos) : Prop :=
  unixSeconds value = (Integration.linuxOn schedule domain).forward physical

/-- A UTC Parquet logical timestamp keeps the instant interpretation. -/
def parquetUtc (unit : Parquet.TimeUnit) : Parquet.Metadata := ⟨unit, true⟩

inductive ParquetRounding where
  | exact
  | floor
  deriving DecidableEq, Repr

/-- Write the modern INT64 TIMESTAMP payload. Floor is an explicit application policy.
    Both paths use the target's checked signed 64-bit range. -/
def toParquet {source : TickUnit} (value : Ticks .utcInstant source)
    (unit : Parquet.TimeUnit) (rounding : ParquetRounding) : Except ConversionError Int64 :=
  match rounding with
  | .exact => (parquetUtc unit).encode value
  | .floor => WordFormat.int64.encode value unit.tickUnit .floor

/-- Extract Python's UTC Gregorian date and convert it to the Parquet DATE day payload. -/
def Python.UtcDateTime.toParquetDate? (value : Python.UtcDateTime) : Option ParquetDate.Payload :=
  ParquetDate.ofCivil? (CivilTime.ofTicks value.toMicros).date

end Silmaril.Languages.DateTime
