module

public import Silmaril.Languages.DateTime.Interop.Defs
import Silmaril.Numeric.UnixRepresentation.Binary64.Thms
import Silmaril.Formats.DateInterop.Thms
import Silmaril.Proofs.Languages.DateTime.Interop

public section

namespace Silmaril.Languages.DateTime

open Numeric.Timestamp Numeric.UnixRepresentation Numeric.UnixClock
open Numeric.UnixProfiles
open Numeric.Ieee754
open Formats.ColumnarTimestamp
open Formats.DateInterop

/-- Exact Parquet conversion succeeds precisely for the payload with the same instant. -/
theorem parquet_exact {source : TickUnit} {value : Ticks .utcInstant source}
    {unit : Parquet.TimeUnit} {payload : Int64} :
    toParquet value unit .exact = .ok payload ↔
      value.denote = ((parquetUtc unit).decode payload).denote :=
  Proofs.Languages.DateTime.parquet_exact

/-- On success the explicit floor policy loses less than one positive destination tick.
    The error is measured in nanoseconds and is nonnegative, including before the epoch. -/
theorem parquet_floor {source : TickUnit} {value : Ticks .utcInstant source}
    {unit : Parquet.TimeUnit} {payload : Int64}
    (encoded : toParquet value unit .floor = .ok payload) :
    let loss := value.denote.ticks - ((parquetUtc unit).decode payload).denote.ticks
    0 ≤ loss ∧ loss < unit.tickUnit.nanosecondsPerTick :=
  Proofs.Languages.DateTime.parquet_floor encoded

/-- Reading the Parquet DATE payload recovers the extracted UTC date. -/
theorem python_parquet_date {value : Python.UtcDateTime} {payload : ParquetDate.Payload}
    (encoded : value.toParquetDate? = some payload) :
    ParquetDate.toCivil payload = (CivilTime.ofTicks value.toMicros).date :=
  ParquetDate.toCivil_ofCivil? encoded

/-- Chrono and Go expose the same floor seconds on a shared nominal instant. -/
theorem chrono_go_seconds {chrono : Chrono.UtcDateTime} {go : Go.Time} {payload : Int64}
    (same : chrono.toTicks = go.toTicks) (observed : go.unixCount? .second = some payload) :
    chrono.timestamp = payload.toInt :=
  Proofs.Languages.DateTime.chrono_go_seconds same observed

theorem rust_systemTime_roundtrip (value : Rust.SystemTime) :
    Rust.SystemTime.ofTicks? value.toTicks = some value :=
  Proofs.Languages.DateTime.rust_systemTime_roundtrip value

/-- The UTC datetime range fits the binary64 encoder, with the usual nearest-even precision. -/
theorem python_timestamp_encode (value : Python.UtcDateTime) :
    Binary64.encodeRne value.toMicros .second = .ok value.timestamp :=
  Proofs.Languages.DateTime.python_timestamp_encode value

theorem python_timestamp_halfUlp (value : Python.UtcDateTime) :
    ∃ rounded : ℚ, value.timestamp.toRat? = some rounded ∧
      |Binary64.count value.toMicros .second - rounded| ≤
        Binary64.ulp (Binary64.count value.toMicros .second) / 2 :=
  Binary64.encodeRne_halfUlp (python_timestamp_encode value)

/-- On the positive Linux leap profile the observed Unix coordinate is one nominal
    second below the matching sharp convention throughout the inserted interval. -/
theorem linux_wall_inserted_second (offset day : Int) {domain : Set ℝ} (physical : domain)
    {value : UnixNanos} (observed : ObservesLinuxWall (Integration.oneEvent .insert offset day)
      physical value) (inserted : physical.val ∈ Integration.insertedSecond offset day) :
    ((Integration.oneEvent .insert offset day).sharpOn domain).forward physical -
      unixSeconds value = 1 :=
  Proofs.Languages.DateTime.linux_wall_inserted_second offset day physical observed inserted

end Silmaril.Languages.DateTime
