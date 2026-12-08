module

public import Silmaril.Data.TimeSeries.Datetime.Interop.Defs
import Silmaril.Data.TimeSeries.Datetime.Thms
import Silmaril.Formats.DatetimeInterop.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Numeric.UnixRepresentation.Thms

public section

namespace Silmaril.Proofs.Data.TimeSeries.Datetime.Interop

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Data.TimeSeries.Datetime.Interop
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)
open Silmaril.Numeric.Timestamp (ConversionError Kind TickUnit Ticks)
open Silmaril.Numeric.UnixRepresentation (WordFormat)

variable {n : Nat} {Value : Type*}

private theorem series_ext {Time Value : Type*} {s₁ s₂ : Series n Time Value}
    (ht : s₁.timestamps = s₂.timestamps) (hv : s₁.values = s₂.values) : s₁ = s₂ := by
  change Series.ofColumns s₁.timestamps s₁.values = Series.ofColumns s₂.timestamps s₂.values
  rw [ht, hv]

theorem toInteropInt64_eq_toWordTimestamps (unit : TimeUnit) (s : Series n Nanoseconds Value) :
    toInteropInt64 unit s = toWordTimestamps .int64 unit.tickUnit .exact s := rfl

theorem toInteropInt64_eq_ok_iff {unit : TimeUnit}
    {s : Series n Nanoseconds Value} {s' : Series n Int64 Value} :
    toInteropInt64 unit s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, Formats.DatetimeInterop.decode unit (s'.timestamps i) = s.timestamps i := by
  rw [toInteropInt64_eq_toWordTimestamps, toWordTimestamps_exact_eq_ok_iff]
  constructor
  · rintro ⟨hvals, hden⟩
    refine ⟨hvals, fun i => ?_⟩
    have h1 := hden i
    have h2 : (s.timestamps i).denote = s.timestamps i := by
      cases s.timestamps i
      simp [Ticks.denote, TickUnit.nanosecondsPerTick]
    rw [h2] at h1
    exact h1.symm
  · rintro ⟨hvals, hdec⟩
    refine ⟨hvals, fun i => ?_⟩
    have h2 : (s.timestamps i).denote = s.timestamps i := by
      cases s.timestamps i
      simp [Ticks.denote, TickUnit.nanosecondsPerTick]
    rw [h2]
    exact (hdec i).symm

theorem ofInteropInt64_toInteropInt64 {unit : TimeUnit}
    {s : Series n Nanoseconds Value} {s' : Series n Int64 Value}
    (h : toInteropInt64 unit s = .ok s') :
    ofInteropInt64 unit s' = s := by
  rcases toInteropInt64_eq_ok_iff.mp h with ⟨hvals, hdec⟩
  exact series_ext (funext hdec) hvals

theorem ofInteropInt64_eq_toNanoseconds_ofWordTimestamps (unit : TimeUnit)
    (s : Series n Int64 Value) :
    ofInteropInt64 unit s =
      toNanoseconds (ofWordTimestamps .int64 .utcInstant unit.tickUnit s) := rfl

end Silmaril.Proofs.Data.TimeSeries.Datetime.Interop
