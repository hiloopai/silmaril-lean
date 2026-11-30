module

public import Silmaril.Numeric.Gregorian.DateConversionComparison.Defs
public import Init.Data.SInt

/-!
# Neri–Schneider eras converter from Joffe's Article 2

Source: `algorithms/neri_schneider_eras.hpp` at
`benjoffe/fast-date-benchmarks@e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`.
All days use the Unix epoch. The word models use the C++20 conversions
between 32-bit signed and unsigned integers.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.NeriSchneiderEras

open DateConversionReferences
open DateConversionReferences.Internal (marchYear signed32 unsigned)

/-- Source `s`, the number of 400-year eras in the bias. -/
def eraBias : Int := 14694

/-- Source `K`, the day bias including the March-to-Unix origin difference. -/
def dayBias : Int := 719468 + 146097 * eraBias

/-- Source `L`, the year bias, in astronomical years. -/
def yearBias : Int := 400 * eraBias

/-- Integer decoder. Split at the biased March origin, reuse the ordinary
Neri–Schneider arithmetic on the remainder, and restore the signed era. -/
def decode (day : Int) : CivilDate :=
  let era := (day + dayBias) / 146097
  let withinEra := (day + dayBias) % 146097
  let date := NeriSchneider.decode (withinEra - NeriSchneider.dayShift)
  { date with year := date.year + NeriSchneider.yearShift + 400 * (era - eraBias) }

/-- The source's within-era unsigned EAF and March-to-civil mapping,
with the year still relative to the era. -/
def decodeEraWord (dayOfEra : Int) : CivilDate :=
  let n₁ := unsigned 32 (4 * dayOfEra + 3)
  let c := n₁ / 146097
  let n₂ := unsigned 32 (4 * (n₁ % 146097 / 4) + 3)
  let p₂ := unsigned 64 (2939745 * n₂)
  let z := unsigned 32 (p₂ / 4294967296)
  let yearDay := unsigned 32 p₂ / 2939745 / 4
  let n₃ := unsigned 32 (2141 * yearDay + 197913)
  let m := n₃ / 65536
  let d := n₃ % 65536 / 2141
  let j : Int := if yearDay ≥ 306 then 1 else 0
  ⟨100 * c + z + j, (unsigned 32 (m - 12 * j)).toNat, (unsigned 32 (d + 1)).toNat⟩

/-- Source `to_date`. The biased day and the year correction are unsigned
arithmetic; the final year is interpreted as signed. -/
def decodeWord (day : Int32) : CivilDate :=
  let n := unsigned 32 (day.toInt + dayBias)
  let era := n / 146097
  let date := decodeEraWord (n % 146097)
  { date with year := signed32 (date.year + 400 * era - yearBias) }

/-- The civil day observed in the result of the signed-input word decoder. -/
def effectiveDay (day : Int32) : Int :=
  if -dayBias ≤ day.toInt then day.toInt else day.toInt + 4294967296

/-- Integer inverse with the source's March adjustment and distinct year and day biases. -/
def encode (date : CivilDate) : Int :=
  let j : Int := if date.month ≤ 2 then 1 else 0
  let y := date.year + yearBias - j
  let c := y / 100
  let m := (date.month : Int) + 12 * j
  365 * y + y / 4 - c + c / 4 + (979 * m - 2919) / 32 + ((date.day : Int) - 1) - dayBias

/-- The biased March year must be represented as an unsigned integer before
the source divisions by 4 and 100. -/
def AlignedYear (date : CivilDate) : Prop :=
  0 ≤ marchYear date + yearBias ∧ marchYear date + yearBias < 4294967296

/-- Guard for exact signed civil encoding. The signed output must fit
independently of the biased year used by the divisions. -/
def EncodeRange (date : CivilDate) : Prop :=
  date.Valid ∧ AlignedYear date ∧ DateConversionComparison.Int32DayRange (encode date)

/-- Source `to_rata_die`. The conversion of the year to unsigned precedes the bias.
The last subtraction and the conversion to signed keep the low 32 bits. -/
def encodeWord (year : Int32) (month day : UInt32) : Int32 :=
  let j : Int := if month.toNat ≤ 2 then 1 else 0
  let y := unsigned 32 (unsigned 32 year.toInt + yearBias - j)
  let m := unsigned 32 ((month.toNat : Int) + 12 * j)
  let d := unsigned 32 ((day.toNat : Int) - 1)
  let c := y / 100
  let yearDays := unsigned 32 (365 * y + y / 4 - c + c / 4)
  let monthDays := unsigned 32 (979 * m - 2919) / 32
  let n := unsigned 32 (yearDays + monthDays + d)
  Int32.ofInt (n - dayBias)

end Silmaril.Numeric.Gregorian.NeriSchneiderEras
