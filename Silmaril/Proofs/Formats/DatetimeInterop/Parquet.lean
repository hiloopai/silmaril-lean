module

public import Silmaril.Formats.DatetimeInterop.Defs
import Silmaril.Numeric.Timestamp.Thms

public section

namespace Silmaril.Proofs.Formats.DatetimeInterop

open Silmaril.Formats.DatetimeInterop
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)
open Silmaril.Numeric.Timestamp

theorem encode_eq_ok_iff {unit : TimeUnit} {value : Nanoseconds} {payload : Int64} :
    encode unit value = .ok payload ↔ decode unit payload = value := by
  change value.toInt64 unit.tickUnit = .ok payload ↔
    (Ticks.ofInt64 .utcInstant unit.tickUnit payload).denote = value
  have denotation : value.denote = value := by
    cases value
    simp [Ticks.denote, TickUnit.nanosecondsPerTick]
  rw [Ticks.toInt64_eq_ok_iff, denotation]
  exact eq_comm

theorem encode_succeeds_iff (unit : TimeUnit) (value : Nanoseconds) :
    (∃ payload, encode unit value = .ok payload) ↔
      let scale := unit.tickUnit.nanosecondsPerTick
      value.ticks % scale = 0 ∧
        Int64.minValue.toInt ≤ value.ticks / scale ∧ value.ticks / scale ≤ Int64.maxValue.toInt := by
  change (∃ payload, value.toInt64 unit.tickUnit = .ok payload) ↔ _
  have denotation : value.denote.ticks = value.ticks := Int.mul_one _
  by_cases aligned : value.ticks % unit.tickUnit.nanosecondsPerTick = 0 <;>
    simp [Ticks.toInt64, Ticks.rescale, denotation, aligned]
  split <;> simp_all

end Silmaril.Proofs.Formats.DatetimeInterop
