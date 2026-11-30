module

public import Silmaril.Languages.DateTime.Interop.Defs
import Silmaril.Numeric.UnixRepresentation.Thms
import Silmaril.Numeric.UnixRepresentation.Binary64.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Numeric.UnixProfiles.Integration.Thms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Languages.DateTime

open Silmaril.Languages.DateTime
open Silmaril.Numeric.Timestamp Silmaril.Numeric.UnixRepresentation
open Silmaril.Numeric.UnixClock
open Silmaril.Numeric.Ieee754
open Silmaril.Numeric.UnixProfiles
open Silmaril.Formats.ColumnarTimestamp

theorem parquet_exact {source : TickUnit} {value : Ticks .utcInstant source}
    {unit : Parquet.TimeUnit} {payload : Int64} :
    toParquet value unit .exact = .ok payload ↔ value.denote = ((parquetUtc unit).decode payload).denote :=
  Ticks.toInt64_eq_ok_iff (kind := .utcInstant) (target := unit.tickUnit)

theorem parquet_floor {source : TickUnit} {value : Ticks .utcInstant source}
    {unit : Parquet.TimeUnit} {payload : Int64}
    (encoded : toParquet value unit .floor = .ok payload) :
    let loss := value.denote.ticks - ((parquetUtc unit).decode payload).denote.ticks
    0 ≤ loss ∧ loss < unit.tickUnit.nanosecondsPerTick :=
  quantize_floor ((WordFormat.encode_eq_ok_iff (format := .int64)
    (kind := .utcInstant) (target := unit.tickUnit) (rounding := .floor)).mp encoded)

theorem chrono_go_seconds {chrono : Chrono.UtcDateTime} {go : Go.Time} {payload : Int64}
    (same : chrono.toTicks = go.toTicks)
    (observed : go.unixCount? .second = some payload) :
    chrono.timestamp = payload.toInt := by
  have checked : WordFormat.int64.encode go.toTicks .second .floor = .ok payload := by
    change (WordFormat.int64.encode go.toTicks .second .floor).toOption = some payload at observed
    cases h : WordFormat.int64.encode go.toTicks .second .floor <;> simp_all [Except.toOption]
  have counts := WordFormat.encode_eq_ok_iff.mp checked
  rw [Chrono.UtcDateTime.timestamp, same]
  exact Option.some.inj (congrArg (Option.map Ticks.ticks) counts)

theorem rust_systemTime_roundtrip (value : Rust.SystemTime) :
    Rust.SystemTime.ofTicks? value.toTicks = some value := by
  have split := Timespec.ofTicks_toTicks
    (⟨value.seconds.toInt, value.subsecNanos⟩ : Timespec .utcInstant)
  change Timespec.ofTicks value.toTicks = ⟨value.seconds.toInt, value.subsecNanos⟩ at split
  have range : WordFormat.int64.InRange value.seconds.toInt :=
    WordFormat.toInt_inRange (format := .int64) value.seconds
  have same : WordFormat.int64.ofInt value.seconds.toInt range = value.seconds :=
    Int64.toInt_inj.mp (WordFormat.toInt_ofInt (format := .int64) range)
  simp only [Rust.SystemTime.ofTicks?, split, dite_eq_left range, same]

theorem python_timestamp_encode (value : Python.UtcDateTime) :
    Binary64.encodeRne value.toMicros .second = .ok value.timestamp := by
  have lower := value.property.1
  have upper := value.property.2
  change -62135596800000000 ≤ value.toMicros.ticks at lower
  change value.toMicros.ticks < 253402300800000000 at upper
  have lowerRat : (-62135596800000000 : ℚ) ≤ (value.toMicros.ticks : ℚ) := by exact_mod_cast lower
  have upperRat : (value.toMicros.ticks : ℚ) < (253402300800000000 : ℚ) := by exact_mod_cast upper
  change Binary64.encodeRne value.toMicros .second = .ok value.timestamp
  dsimp only [Binary64.encodeRne]
  split
  · rename_i overflow
    rw [RationalRounding.overflowThreshold_value] at overflow
    change (2 : ℚ) ^ (1024 : Nat) - 2 ^ (970 : Nat) ≤
      |((value.toMicros.ticks * 1000 : Int) : ℚ) / 1000000000| at overflow
    push_cast at overflow
    have small : |(value.toMicros.ticks : ℚ) * 1000 / 1000000000| ≤ 253402300800 := by
      rw [abs_le]
      constructor <;> linarith
    have power : (1 : ℚ) ≤ 2 ^ (970 : Nat) := one_le_pow₀ (by norm_num)
    rw [show (1024 : Nat) = 54 + 970 by decide, pow_add,
      show (2 : ℚ) ^ (54 : Nat) = 18014398509481984 by norm_num] at overflow
    have cutoff : (253402300800 : ℚ) < 18014398509481984 * 2 ^ (970 : Nat) - 2 ^ (970 : Nat) := by
      calc
        _ < (18014398509481983 : ℚ) := by norm_num
        _ ≤ 18014398509481983 * 2 ^ (970 : Nat) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left power (by norm_num : (0 : ℚ) ≤ 18014398509481983)
        _ = _ := by
          rw [show (18014398509481983 : ℚ) = 18014398509481984 - 1 by norm_num, sub_mul, one_mul]
    exact (not_lt_of_ge (overflow.trans small) cutoff).elim
  · rfl

theorem linux_wall_inserted_second (offset day : Int) {domain : Set ℝ} (physical : domain)
    {value : UnixNanos} (observed : ObservesLinuxWall (Integration.oneEvent .insert offset day)
      physical value) (inserted : physical.val ∈ Integration.insertedSecond offset day) :
    ((Integration.oneEvent .insert offset day).sharpOn domain).forward physical -
      unixSeconds value = 1 := by
  rw [show unixSeconds value =
    (Integration.linuxOn (Integration.oneEvent .insert offset day) domain).forward physical
    from observed]
  have delta := Integration.sharp_linux_insert_delta offset day domain physical
  dsimp only at delta
  split at delta
  · exact delta
  · have disagree :=
      (Integration.sharp_linux_insert_disagrees offset day domain physical).mpr inserted
    exact (disagree (sub_eq_zero.mp delta)).elim

end Silmaril.Proofs.Languages.DateTime
