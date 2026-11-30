module

public import Silmaril.Formats.PackedDateTime.Defs
import Silmaril.Proofs.Formats.PackedDateTime.Codec

/-! # Domains and round trips for the compact and packed profiles -/

public section

namespace Silmaril.Formats.PackedDateTime

open Numeric.Gregorian (CivilDate)
open ISO8601 (LocalDateTime)

namespace Compact

/-- The parser and renderer are inverse on accepted inputs at the same pivot. -/
theorem parse_eq_some_iff {pivot : Nat} {input : String} {reading : LocalDateTime} :
    parse? pivot input = some reading ↔ render? pivot reading = some input :=
  Proofs.Formats.PackedDateTime.Compact.parse_eq_some_iff

/-- Rendering requires a valid pivot, an in-window year and exact minute precision. -/
theorem render_eq_none_iff (pivot : Nat) (reading : LocalDateTime) :
    render? pivot reading = none ↔
      ¬ (pivot ≤ 9900 ∧ (pivot : Int) ≤ reading.date.year ∧
        reading.date.year < (pivot : Int) + 100 ∧ reading.second.val = 0 ∧ reading.nanosecond.val = 0) := by
  unfold render?
  dsimp only
  split <;> simp_all

end Compact

namespace Packed

/-- Valid dates with four-digit year magnitudes encode, including year zero. -/
theorem ofCivil_eq_none_iff (date : CivilDate) :
    ofCivil? date = none ↔ ¬ (-9999 ≤ date.year ∧ date.year ≤ 9999 ∧ date.Valid) := by
  unfold ofCivil?
  split <;> simp_all

/-- Encoding and decoding are inverse on every admitted date and packed integer. -/
theorem toCivil_eq_some_iff {code : Int} {date : CivilDate} :
    toCivil? code = some date ↔ ofCivil? date = some code :=
  Proofs.Formats.PackedDateTime.Packed.toCivil_eq_some_iff

/-- The extreme accepted codes are the December 31 codes in years ±9999. -/
theorem code_bounds {code : Int} {date : CivilDate} (h : toCivil? code = some date) :
    -99991231 ≤ code ∧ code ≤ 99991231 :=
  Proofs.Formats.PackedDateTime.Packed.code_bounds h

/-- Translation to and from the signed Parquet DATE day count is inverse on success. -/
theorem toParquetDate_eq_some_iff {code : Int} {value : DateInterop.ParquetDate.Payload} :
    toParquetDate? code = some value ↔ ofParquetDate? value = some code :=
  Proofs.Formats.PackedDateTime.Packed.toParquetDate_eq_some_iff

/-- Every valid packed date fits the signed INT32 epoch-day representation. -/
theorem toParquetDate_isSome_iff (code : Int) :
    (toParquetDate? code).isSome = (toCivil? code).isSome :=
  Proofs.Formats.PackedDateTime.Packed.toParquetDate_isSome_iff code

/-- Parquet DATE payloads decode to valid dates. Packing checks their year range. -/
theorem ofParquetDate_isSome_iff (value : DateInterop.ParquetDate.Payload) :
    (ofParquetDate? value).isSome = true ↔
      -9999 ≤ (DateInterop.ParquetDate.toCivil value).year ∧
        (DateInterop.ParquetDate.toCivil value).year ≤ 9999 :=
  Proofs.Formats.PackedDateTime.Packed.ofParquetDate_isSome_iff value

end Packed

end Silmaril.Formats.PackedDateTime
