module

public import Silmaril.Data.TimeSeries.Datetime.Interop.Defs
import Silmaril.Proofs.Data.TimeSeries.Datetime.Interop

/-! # Public laws for the `Formats.DatetimeInterop` and `UnixClock` bridges -/

public section

namespace Silmaril.Data.TimeSeries.Datetime.Interop

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds Projection)
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

/-- For `.utcInstant` ticks, `epochSeconds` coincides with `UnixClock.unixSeconds`. -/
@[simp] theorem epochSeconds_eq_unixSeconds {unit : TickUnit}
    (t : Ticks .utcInstant unit) :
    epochSeconds t = Silmaril.Numeric.UnixClock.unixSeconds t := rfl

/-- `unitSeconds` coincides with `UnixInterop.tickSeconds`. -/
@[simp] theorem unitSeconds_eq_tickSeconds (unit : TickUnit) :
    unitSeconds unit = Silmaril.Numeric.UnixInterop.tickSeconds unit := rfl

variable {n : Nat} {α : Type} {Value : Type*}

@[simp] theorem timestamps_ofProjections (s : Series n (Projection α) Value) :
    (ofProjections s).timestamps = fun i => (s.timestamps i).ticks := rfl

@[simp] theorem values_ofProjections (s : Series n (Projection α) Value) :
    (ofProjections s).values = s.values := rfl

theorem toInteropInt64_eq_toWordTimestamps (unit : TimeUnit) (s : Series n Nanoseconds Value) :
    toInteropInt64 unit s = toWordTimestamps .int64 unit.tickUnit .exact s :=
  Proofs.Data.TimeSeries.Datetime.Interop.toInteropInt64_eq_toWordTimestamps unit s

theorem toInteropInt64_eq_ok_iff {unit : TimeUnit}
    {s : Series n Nanoseconds Value} {s' : Series n Int64 Value} :
    toInteropInt64 unit s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, Formats.DatetimeInterop.decode unit (s'.timestamps i) = s.timestamps i :=
  Proofs.Data.TimeSeries.Datetime.Interop.toInteropInt64_eq_ok_iff

theorem ofInteropInt64_toInteropInt64 {unit : TimeUnit}
    {s : Series n Nanoseconds Value} {s' : Series n Int64 Value}
    (h : toInteropInt64 unit s = .ok s') :
    ofInteropInt64 unit s' = s :=
  Proofs.Data.TimeSeries.Datetime.Interop.ofInteropInt64_toInteropInt64 h

theorem toEpochSeconds_ofInteropInt64_toInteropInt64 {unit : TimeUnit}
    {s : Series n Nanoseconds Value} {s' : Series n Int64 Value}
    (h : toInteropInt64 unit s = .ok s') :
    toEpochSeconds (ofInteropInt64 unit s') = toEpochSeconds s := by
  rw [ofInteropInt64_toInteropInt64 h]

theorem ofInteropInt64_eq_toNanoseconds_ofWordTimestamps (unit : TimeUnit)
    (s : Series n Int64 Value) :
    ofInteropInt64 unit s =
      toNanoseconds (ofWordTimestamps .int64 .utcInstant unit.tickUnit s) :=
  Proofs.Data.TimeSeries.Datetime.Interop.ofInteropInt64_eq_toNanoseconds_ofWordTimestamps unit s

end Silmaril.Data.TimeSeries.Datetime.Interop
