module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.Gregorian.Defs

/-! # Proleptic Gregorian ecclesiastical Easter

This computus uses astronomical years and Euclidean division. Its observation
is the number of days from March 22 in the given year. Historical observance
and Julian/Orthodox computus are outside this specification.

The source models are arithmetic transcriptions of [Fast Easter][article]
and the [pinned C++ header][cpp]. The word reductions model unsigned C++
arithmetic at each observation. Consecutive operations at the same width may
share a reduction. See the [source contracts][contracts] for ranges and hashes.

[article]: https://www.benjoffe.com/fast-easter
[cpp]: https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/easter/algorithms/benjoffe.hpp
[contracts]: ../../../../docs/projects/fast-gregorian/easter.md
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.Easter

/-- March-based Gregorian weekday term, before adding the day within the year. -/
def marchYear (year : Int) : Int :=
  year + year / 4 - year / 100 + year / 400

/-- Canonical Reingold–Dershowitz epact, with the century numbered from one.
    The pinned comparator uses the same formula with C++ division. -/
def epact (year : Int) : Int :=
  let century := year / 100 + 1
  (14 + 11 * (year % 19) - 3 * century / 4 + (5 + 8 * century) / 25) % 30

/-- The corrected paschal full moon as a day offset from March 22. -/
def fullMoonOffset (year : Int) : Int :=
  let t := epact year
  28 - t - (if t = 0 ∨ (t = 1 ∧ 10 < year % 19) then 1 else 0)

/-- Canonical Gregorian computus. Take the first Sunday strictly after the
    ecclesiastical full moon, even when the full moon itself is a Sunday. -/
def offset (year : Int) : Int :=
  let moon := fullMoonOffset year
  moon + (7 - (marchYear year + 3 + moon) % 7)

/-- Unix day index of March 22 in an astronomical Gregorian year. -/
def march22 (year : Int) : DayIndex :=
  365 * year + year / 4 - year / 100 + year / 400 + 21 - 719468

/-- Interpret an Easter offset as Gregorian month/day fields in the given year.
    The interpretation is valid for offsets 0 through 34 inclusive. -/
def dateOfOffset (year days : Int) : CivilDate :=
  if days < 10 then ⟨year, 3, (22 + days).toNat⟩ else ⟨year, 4, (days - 9).toNat⟩

/-- The canonical Easter civil date. -/
def date (year : Int) : CivilDate := dateOfOffset year (offset year)

/-- The canonical Easter day on the common Unix day scale. -/
def dayIndex (year : Int) : DayIndex := march22 year + offset year

namespace Source

/-- Unsigned 32-bit conversion. -/
def word32 (x : Int) : Int := x % 2^32

/-- Unsigned 64-bit conversion. -/
def word64 (x : Int) : Int := x % 2^64

/-- Signed interpretation of the low 32 bits, as in C++20 conversion. -/
def signed32 (x : Int) : Int := word32 (x + 2^31) - 2^31

/-- Numerical value of a C++ comparison. -/
def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- The integer model of `easter_benjoffe`, on signed 32-bit year inputs.
    The function returns the unsigned offset from March 22. -/
def mainOffset (year : Int) : Int :=
  let y := word32 (year + 11103600)
  let c := word64 (y * (2^32 / 100 + 1)) / 2^32
  let a := word64 (c * (2^32 * 8 / 25 + 1)) / 2^32
  let b := word64 (y * (2^32 / 19 + 1 + 11 * 2^32))
  let d := bit (0x90000000 < word32 b)
  let e := b / 2^32
  let f := c - c / 4
  let g := word32 (a - f + e)
  let h := word64 (g * (2^32 / 30 + 1)) / 2^32
  let i := (g + 2 * h) % 32
  let j := 31 - i - bit (i ≤ d)
  let k := y + y / 4 - f + j
  let m := word32 (k * (2^32 * 6 / 7)) / 2^29
  word32 (j + m - 3)

/-- Epact step shared by the two readable formulas before the correction. -/
def readablePhase (y : Int) : Int :=
  let c := y / 100
  signed32 (11 * (y % 19) - (c - c / 4) + c * 8 / 25)

/-- Readable article pseudocode with its original bias, positive mod 30 and
    exact mod 7. Its internal anchor is three days earlier than March 22. -/
def articleOffset (year : Int) : Int :=
  let y := word32 (year + 11103600)
  let i := readablePhase y % 30
  let j := 31 - i - bit (i ≤ bit (10 < y % 19))
  let k := word32 (marchYear y + j)
  word32 (j + (7 - k % 7) - 3)

/-- Pinned readable C++ profile, with its own bias and signed floor reciprocal
    for mod 30. The weekday multiply and addition take place in UInt32. -/
def readableOffset (year : Int) : Int :=
  let y := word32 (year + 73803600)
  let x := readablePhase y
  let i := word32 (x - 30 * ((286331153 * x + 143165576) / 2^33))
  let e := word32 (28 - i - bit (i ≤ bit (10 < y % 19)))
  let w := word32 ((marchYear y + e) * (2^32 * 6 / 7) + 0x92490000) / 2^29
  word32 (e + w)

/-- Packed three-bit lanes selected by the Metonic residue in the narrow source. -/
def narrowSelect (a z : Int) : Int :=
  let sh := (3 * a).toNat
  let q := (5392099833419275 : Int) / 2^sh % 8
  let r := (116588730010054835 : Int) / 2^sh % 8
  z + (q + bit (z < r)) * 7

/-- Pinned solver-generated `easter_benjoffe_narrow` profile. On its theorem
    domain the table index is in 0..18, so the shift is in 0..54. -/
def narrowOffset (year : Int) : Int :=
  let yrs := word32 (year + 400)
  let cen := yrs / 100
  let rd := word32 (cen - yrs - yrs / 4 - cen / 4)
  let z := word64 (rd * ((2^40 / 7 + 1) * 2^24)) / 2^61
  let y := word32 year
  let a := word32 (y - (word64 (y * 226050911) / 2^32) * 19)
  word32 (narrowSelect a z)

/-- Optional packed month/day observation displayed in the article and the
    commented C++ example, from the main routine's offset. -/
def packedDate (year : Int) : CivilDate :=
  let v := word32 (mainOffset year + 118)
  ⟨year, (v / 32).toNat, (v % 32 + v / 128).toNat⟩

/-- Literal pinned Reingold–Dershowitz comparator with C++ truncated division,
    signed remainder, and the unsigned conversion of the adjusted moon.
    Signed intermediate arithmetic is required to fit the source types. -/
def comparatorOffset (year : Int) : Int :=
  let c := year.tdiv 100 + 1
  let a := year.tmod 19
  let s := (14 + 11 * a - (c * 3).tdiv 4 + (5 + 8 * c).tdiv 25).tmod 30
  let t := if s < 0 then s + 30 else s
  let d := word32 (28 - (t + bit (t = 0 ∨ (t = 1 ∧ 10 < a))))
  let w := word32 (year + year.tdiv 4 - year.tdiv 100 + year.tdiv 400 + 3 + d) % 7
  signed32 (d + 7 - w)

end Source
end Silmaril.Numeric.Gregorian.Easter
