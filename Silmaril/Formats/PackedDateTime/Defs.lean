module

public import Silmaril.Formats.DateInterop.Defs
public import Silmaril.Formats.ISO8601.Defs

/-! # Bounded compact datetime text and signed packed dates

These project profiles use the proleptic Gregorian calendar with astronomical
year numbering. See docs/projects/numerics/packed-datetime.md for their contracts.
-/

@[expose] public section

namespace Silmaril.Formats.PackedDateTime

open Numeric.Gregorian (CivilDate)
open ISO8601 (LocalDateTime)

namespace Compact

namespace Internal

def parsePair (a b : Char) : Option Nat := Numeric.DecimalText.parseNat [a, b]

def renderPair (value : Nat) : Char × Char :=
  ((value / 10).digitChar, (value % 10).digitChar)

def expandYear (pivot yy : Nat) : Int :=
  (pivot : Int) + ((yy : Int) - pivot) % 100

def chars (year month day hour minute : Nat) : List Char :=
  let (y₁, y₂) := renderPair year
  let (m₁, m₂) := renderPair month
  let (d₁, d₂) := renderPair day
  let (h₁, h₂) := renderPair hour
  let (i₁, i₂) := renderPair minute
  [y₁, y₂, m₁, m₂, d₁, d₂, h₁, h₂, i₁, i₂]

def parseChars? (pivot : Nat) : List Char → Option LocalDateTime
  | [y₁, y₂, m₁, m₂, d₁, d₂, h₁, h₂, i₁, i₂] => do
    let yy ← parsePair y₁ y₂
    let month ← parsePair m₁ m₂
    let day ← parsePair d₁ d₂
    let hour ← parsePair h₁ h₂
    let minute ← parsePair i₁ i₂
    (LocalDateTime.ofCivil ⟨expandYear pivot yy, month, day⟩ hour minute 0 0).toOption
  | _ => none

end Internal

/-- Read exactly ten ASCII digits as five pairs yymmddhhMM. The pivot is
the first full year of the 100-year window and must be at most 9900.
Return a local reading with seconds and nanoseconds zero, or none. -/
def parse? (pivot : Nat) (input : String) : Option LocalDateTime :=
  if pivot ≤ 9900 then Internal.parseChars? pivot input.toList else none

/-- Write the canonical ten-digit spelling. The reading must be minute-exact
and its full year must be in the supplied window. -/
def render? (pivot : Nat) (reading : LocalDateTime) : Option String :=
  let date := reading.date
  if pivot ≤ 9900 ∧ (pivot : Int) ≤ date.year ∧ date.year < (pivot : Int) + 100 ∧
      reading.second.val = 0 ∧ reading.nanosecond.val = 0 then
    some (String.ofList (Internal.chars (date.year % 100).toNat date.month date.day
      reading.hour.val reading.minute.val))
  else none

end Compact

namespace Packed

namespace Internal

def magnitude (code : Int) : Int := if code < 0 then -code else code

def codeOf (date : CivilDate) : Int :=
  let suffix := (date.month : Int) * 100 + date.day
  if date.year < 0 then date.year * 10000 - suffix else date.year * 10000 + suffix

def fields (code : Int) : CivilDate :=
  let value := magnitude code
  let year := value / 10000
  ⟨if code < 0 then -year else year, (value / 100 % 100).toNat, (value % 100).toNat⟩

end Internal

/-- Encode a valid date in years −9999 through 9999. A negative year negates
the entire decimal magnitude. Year zero has a positive code. -/
def ofCivil? (date : CivilDate) : Option Int :=
  if -9999 ≤ date.year ∧ date.year ≤ 9999 ∧ date.Valid then
    some (Internal.codeOf date)
  else none

/-- Decode the magnitude as decimal fields with widths 4, 2, 2, padded on the
left with implicit zeros. Reject out-of-width magnitudes, negative codes
with year magnitude zero, and invalid Gregorian dates. -/
def toCivil? (code : Int) : Option CivilDate :=
  let date := Internal.fields code
  if Internal.magnitude code < 100000000 ∧ ¬ (code < 0 ∧ date.year = 0) ∧ date.Valid then
    some date
  else none

/-- Translate decimal fields to a signed epoch-day payload via the civil date. -/
def toParquetDate? (code : Int) : Option DateInterop.ParquetDate.Payload :=
  (toCivil? code).bind DateInterop.ParquetDate.ofCivil?

/-- Translate a Parquet DATE payload to a packed date if its year fits. -/
def ofParquetDate? (value : DateInterop.ParquetDate.Payload) : Option Int :=
  ofCivil? (DateInterop.ParquetDate.toCivil value)

end Packed

end Silmaril.Formats.PackedDateTime
