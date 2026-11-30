/-
Copyright (c) 2025 Ben Joffe
SPDX-License-Identifier: BSL-1.0
-/
module

public import Silmaril.Numeric.Gregorian.Defs

/-!
# Ben Joffe's wide fast-date-64

The input is a signed Unix epoch day, with zero at 1970-01-01. The
[article](https://www.benjoffe.com/fast-date-64) calls it a rata die.
The two decoding profiles follow [the wide range-test implementation]
(https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/tests/rangetest_fast_64.cpp#L22-L78)
by Ben Joffe (2025, BSL-1.0). The tested limits are on
[lines 133–138](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/tests/rangetest_fast_64.cpp#L133-L138).
-/

@[expose] public section

namespace Silmaril.Numeric.BenJoffeFastDate64

open Gregorian (CivilDate)

/-- The two compile-time branches of the wide implementation. -/
inductive Profile where
  | arm
  | other
  deriving DecidableEq, Repr

def Profile.scale : Profile → Int
  | .arm => 1
  | .other => 32

def minDay : Int := -690527216974164
def maxDay : Int := 690527217032721

def InRange (day : Int) : Prop := minDay ≤ day ∧ day ≤ maxDay

instance (day : Int) : Decidable (InRange day) :=
  inferInstanceAs (Decidable (minDay ≤ day ∧ day ≤ maxDay))

def eras : Int := 4726498270
def dayShift : Int := 146097 * eras - 719469
def yearShift : Int := 400 * eras - 1
def radix : Int := 2 ^ 64
def centuryMultiplier : Int := 505054698555331
def yearMultiplier : Int := 50504432782230121
def dayMultiplier (profile : Profile) : Int := 8619973866219416 * 32 / profile.scale

/-- Century obtained by the first unsigned multiply-high. -/
def century (rev : Int) : Int := centuryMultiplier * rev / radix

/-- Reverse Gregorian day mapped to the reverse Julian year calculation. -/
def julian (rev : Int) : Int := rev - century rev / 4 + century rev

/-- Upper budget for the scaled year-part error, in units of 1/1461. -/
def Profile.yearPartBudget : Profile → Int
  | .arm => 581
  | .other => 18570

def yearPart (profile : Profile) (jul : Int) : Int :=
  24451 * profile.scale * (yearMultiplier * jul % radix) / radix

/-- Month/day numerator before the optional January/February phase change. -/
def monthNumerator (profile : Profile) (year yearPart : Int) : Int :=
  (year % 4) * (16 * profile.scale) + 30556 * profile.scale - yearPart

/-- Turn the reconstructed March-based year and scaled fractional part into
the civil fields. Euclidean modulo takes the low two year bits. -/
def finish (profile : Profile) (year part : Int) : CivilDate :=
  let bumpOther := part < 3952 * profile.scale
  let n := monthNumerator profile year part -
    (if profile = .other ∧ bumpOther then 24576 * profile.scale else 0)
  let m := n / (2048 * profile.scale)
  let d := dayMultiplier profile * (n % (2048 * profile.scale)) / radix
  let bump := if profile = .arm then m > 12 else bumpOther
  ⟨year + (if bump then 1 else 0),
    (if profile = .arm ∧ bump then m - 12 else m).toNat, (d + 1).toNat⟩

/-- Unbounded arithmetic transcription of the wide decoder. -/
def decode (profile : Profile) (day : Int) : CivilDate :=
  let jul := julian (dayShift - day)
  let year := yearShift - yearMultiplier * jul / radix
  finish profile year (yearPart profile jul)

/-- Zero-based month start in a March-based year (March = 3, February = 14). -/
def marchMonthStart (month : Int) : Int := (979 * month - 2919) / 32

/-- The March-year polynomial in the linked inverse, with the era bias removed. -/
def marchYearStart (year : Int) : Int :=
  365 * year + year / 4 - year / 100 + year / 400 - 719468

/-- Signed Unix epoch day from the inverse arithmetic. Use with a valid civil
date. The article's era bias cancels under Euclidean division, and its January
and February phase is the March-based month formula with 12 added to the month.
[Inverse source](https://www.benjoffe.com/fast-date#inverse). -/
def encode (date : CivilDate) : Int :=
  let bump := date.month ≤ 2
  let year := date.year - (if bump then 1 else 0)
  let month := (date.month : Int) + (if bump then 12 else 0)
  marchYearStart year + marchMonthStart month + date.day - 1

end Silmaril.Numeric.BenJoffeFastDate64
