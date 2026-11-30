module

import Silmaril.Formats.ColumnarTimestamp.Thms
import Silmaril.Formats.ISO8601.Defs
meta import Silmaril.Formats.ColumnarTimestamp.Defs
meta import Silmaril.Formats.ISO8601.Defs

/-! Known-offset text to a modern UTC-adjusted Parquet TIMESTAMP payload. -/

namespace Silmaril.Formats.Parquet.Timestamp

private def adjusted (unit : ColumnarTimestamp.Parquet.TimeUnit) :
    ColumnarTimestamp.Parquet.Metadata := ⟨unit, true⟩

private def textToParquet (unit : ColumnarTimestamp.Parquet.TimeUnit) (text : String) :
    Except ISO8601.Error Int64 := do
  let value ← ISO8601.parse text
  ((adjusted unit).encode value.utcTicks).mapError ISO8601.Error.conversion

-- Successful encoding preserves the nominal coordinate of the parsed value.
example {unit : ColumnarTimestamp.Parquet.TimeUnit} {value : ISO8601.OffsetDateTime}
    {payload : Int64} (text : String) (parsed : ISO8601.parse text = .ok value) :
    textToParquet unit text = .ok payload ↔
      value.utcTicks.denote.ticks = ((adjusted unit).decode payload).denote.ticks := by
  unfold textToParquet
  rw [parsed]
  change (value.utcTicks.toInt64 unit.tickUnit).mapError ISO8601.Error.conversion = .ok payload ↔
    value.utcTicks.denote.ticks = payload.toInt * unit.tickUnit.nanosecondsPerTick
  rw [← ColumnarTimestamp.toInt64_eq_ok_iff (value := value.utcTicks) (target := unit.tickUnit)]
  cases value.utcTicks.toInt64 unit.tickUnit <;> simp [Except.mapError]

-- Offset normalization crosses the epoch. The coarser unit rejects the same input.
#guard textToParquet .nanos "1970-01-01T00:00:59.999999999+00:01" = .ok (-1)
#guard textToParquet .millis "1970-01-01T00:00:59.999999999+00:01" =
  .error (.conversion .precisionLoss)
#guard textToParquet .nanos "2262-04-11T23:47:16.854775808Z" = .error (.conversion .outOfRange)
#guard textToParquet .millis "1970-01-01T00:00:59.999999999-00:00" = .error .invalidOffset

end Silmaril.Formats.Parquet.Timestamp
