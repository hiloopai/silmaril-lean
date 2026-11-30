module

public import Silmaril.Formats.Parquet.ClockTimestamp.Defs
import Silmaril.Formats.Parquet.Int96.Thms
import Silmaril.Numeric.Timestamp.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.ClockTimestamp

open Silmaril.Numeric SystemClock
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.ClockTimestamp
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)

theorem toTimestamp_eq_ok_iff {reading : Reading} {unit : TimeUnit} {word : Int64} :
    toTimestamp reading unit = some (.ok word) ↔
      reading.unixTicks? = some (((instantDescriptor unit).decode word).denote) := by
  unfold toTimestamp
  cases h : reading.unixTicks? with
  | none => simp [Option.map]
  | some ticks =>
    change some (ticks.toInt64 unit.tickUnit) = some (.ok word) ↔ some ticks = _
    have hd : ticks.denote = ticks := by
      cases ticks
      simp [Numeric.Timestamp.Ticks.denote, Numeric.Timestamp.TickUnit.nanosecondsPerTick]
    have he := Numeric.Timestamp.Ticks.toInt64_eq_ok_iff
      (target := unit.tickUnit) (value := ticks) (payload := word)
    rw [hd] at he
    exact ⟨fun eq => congrArg some (he.mp (Option.some.inj eq)),
      fun eq => congrArg some (he.mpr (Option.some.inj eq))⟩

theorem toInt96_eq_some_iff {reading : Reading} {payload : Int96.Payload} :
    toInt96? reading = some payload ↔ reading.unixTicks? = some (payload.toTicks .prolepticUtc) := by
  unfold toInt96?
  cases h : reading.unixTicks? with
  | none => simp [Option.bind]
  | some ticks =>
    change Int96.Payload.ofTicks? .prolepticUtc ticks = some payload ↔ some ticks = _
    constructor
    · intro encoded
      have eq := Int96.Payload.toTicks_ofTicks encoded
      change payload.toTicks .prolepticUtc = ticks.denote at eq
      have hd : ticks.denote = ticks := by
        cases ticks
        simp [Numeric.Timestamp.Ticks.denote, Numeric.Timestamp.TickUnit.nanosecondsPerTick]
      rw [hd] at eq
      exact congrArg some eq.symm
    · intro eq
      cases eq
      exact Int96.Payload.ofTicks_toTicks payload .prolepticUtc

theorem logical96_projection {fields : Logical96} {payload : Int96.Payload}
    (encoded : ofUnixLogical96? fields = some payload) :
    (payload.toTicks .prolepticUtc).ticks = fields.nanoseconds := by
  have eq := Int96.Payload.toTicks_ofTicks encoded
  simpa [Numeric.Timestamp.Ticks.denote, Numeric.Timestamp.TickUnit.nanosecondsPerTick] using
    congrArg Numeric.Timestamp.Ticks.ticks eq

end Silmaril.Proofs.Formats.Parquet.ClockTimestamp
