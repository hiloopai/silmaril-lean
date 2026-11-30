module

public import Silmaril.Numeric.SystemClock.Defs
public import Silmaril.Formats.Parquet.Timestamp.Defs
public import Silmaril.Formats.Parquet.Int96.Defs

/-! Explicit UTC projections from a wall-clock observation to Parquet timestamps. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ClockTimestamp

open Silmaril.Numeric
open Silmaril.Formats.ColumnarTimestamp.Parquet (TimeUnit)

def instantDescriptor (unit : TimeUnit) : Timestamp.Descriptor :=
  ⟨unit, true⟩

/-- Preserve the exact wall reading in the chosen modern TIMESTAMP unit.
    The outer option requires a wall source. The inner result checks precision and range. -/
def toTimestamp (reading : SystemClock.Reading) (unit : TimeUnit) :
    Option (Except Numeric.Timestamp.ConversionError Int64) :=
  reading.unixTicks?.map (instantDescriptor unit).encode

/-- Apply the explicit proleptic UTC policy and check the signed Julian-day range. -/
def toInt96? (reading : SystemClock.Reading) : Option Int96.Payload :=
  reading.unixTicks?.bind (Int96.Payload.ofTicks? .prolepticUtc)

/-- Use the logical pair's fields as Unix epoch seconds and nanoseconds under
    the caller's UTC interpretation. -/
def ofUnixLogical96? (fields : SystemClock.Logical96) : Option Int96.Payload :=
  Int96.Payload.ofTicks? .prolepticUtc
    (⟨fields.nanoseconds⟩ : Numeric.Timestamp.Ticks .utcInstant .nanosecond)

end Silmaril.Formats.Parquet.ClockTimestamp
