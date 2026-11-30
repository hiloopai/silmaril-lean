module

public import Silmaril.Formats.DatetimeInterop.Defs
import Silmaril.Proofs.Formats.DatetimeInterop.Parquet

public section

namespace Silmaril.Formats.DatetimeInterop

open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)

/-- Successful encoding and decoding agree on the nominal nanosecond coordinate. -/
theorem encode_eq_ok_iff {unit : TimeUnit} {value : Nanoseconds} {payload : Int64} :
    encode unit value = .ok payload ↔ decode unit payload = value :=
  Proofs.Formats.DatetimeInterop.encode_eq_ok_iff

theorem decode_encode {unit : TimeUnit} {value : Nanoseconds} {payload : Int64}
    (h : encode unit value = .ok payload) : decode unit payload = value :=
  encode_eq_ok_iff.mp h

/-- The coordinate must lie on the chosen unit grid and its quotient must fit INT64. -/
theorem encode_succeeds_iff (unit : TimeUnit) (value : Nanoseconds) :
    (∃ payload, encode unit value = .ok payload) ↔
      let scale := unit.tickUnit.nanosecondsPerTick
      value.ticks % scale = 0 ∧
        Int64.minValue.toInt ≤ value.ticks / scale ∧ value.ticks / scale ≤ Int64.maxValue.toInt :=
  Proofs.Formats.DatetimeInterop.encode_succeeds_iff unit value

end Silmaril.Formats.DatetimeInterop
