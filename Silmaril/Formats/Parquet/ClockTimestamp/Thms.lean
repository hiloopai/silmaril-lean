module

public import Silmaril.Formats.Parquet.ClockTimestamp.Defs
import Silmaril.Proofs.Formats.Parquet.ClockTimestamp.Laws

public section

namespace Silmaril.Formats.Parquet.ClockTimestamp

open Silmaril.Numeric SystemClock
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)

theorem toTimestamp_eq_ok_iff {reading : Reading} {unit : TimeUnit} {word : Int64} :
    toTimestamp reading unit = some (.ok word) ↔
      reading.unixTicks? = some (((instantDescriptor unit).decode word).denote) :=
  Proofs.Formats.Parquet.ClockTimestamp.toTimestamp_eq_ok_iff

theorem toInt96_eq_some_iff {reading : Reading} {payload : Int96.Payload} :
    toInt96? reading = some payload ↔ reading.unixTicks? = some (payload.toTicks .prolepticUtc) :=
  Proofs.Formats.Parquet.ClockTimestamp.toInt96_eq_some_iff

theorem logical96_projection {fields : Logical96} {payload : Int96.Payload}
    (encoded : ofUnixLogical96? fields = some payload) :
    (payload.toTicks .prolepticUtc).ticks = fields.nanoseconds :=
  Proofs.Formats.Parquet.ClockTimestamp.logical96_projection encoded

/-- The maximum logical seconds word with a zero fraction has no INT96 encoding. -/
theorem logical96_max_outside_int96 :
    (ofUnixLogical96? ⟨(9223372036854775807 : Int64), 0⟩).isNone = true := by decide

end Silmaril.Formats.Parquet.ClockTimestamp
