module

public import Silmaril.Formats.Parquet.Timestamp.Defs
public import Silmaril.Numeric.Duration.Fixed.Defs

/-! # Nominal elapsed time between UTC-adjusted Parquet timestamp payloads -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Duration

open Numeric.Duration.Fixed
open Numeric.Timestamp (ConversionError)

inductive Error where
  | localTimestamp
  | conversion (error : ConversionError)
  deriving DecidableEq, Repr

/-- Interpret two payloads using the same checked leaf descriptor and subtract
    on the nominal Unix coordinate. The caller associates the payloads with the leaf. -/
def elapsedUTC (descriptor : Descriptor) (start stop : Int64) (period : Period)
    (repr : Representation) (mode : Rounding) : Except Error (Value period repr) :=
  if descriptor.isAdjustedToUTC then
    (between (descriptor.decode start) (descriptor.decode stop) period repr mode).mapError .conversion
  else .error .localTimestamp

end Silmaril.Formats.Parquet.Timestamp.Duration
