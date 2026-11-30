module

public import Silmaril.Formats.Parquet.Timestamp.Duration.Defs
import Silmaril.Numeric.Duration.Fixed.Thms

public section

namespace Silmaril.Formats.Parquet.Timestamp.Duration

open Numeric.Duration.Fixed

/-- Exact elapsed time requires UTC adjustment and equals the decoded stop minus start. -/
theorem elapsedUTC_exact_eq_ok_iff {descriptor : Descriptor} {start stop : Int64}
    {period : Period} {repr : Representation} {result : Value period repr} :
    elapsedUTC descriptor start stop period repr .exact = .ok result ↔
      descriptor.isAdjustedToUTC = true ∧
        ((descriptor.decode stop).denote.ticks - (descriptor.decode start).denote.ticks) *
          period.denominator = result.scaled := by
  by_cases utc : descriptor.isAdjustedToUTC = true
  · cases h : between (descriptor.decode start) (descriptor.decode stop) period repr .exact <;>
      simp [elapsedUTC, utc, h, Except.mapError, ← between_exact_eq_ok_iff]
  · simp [elapsedUTC, utc]

end Silmaril.Formats.Parquet.Timestamp.Duration
