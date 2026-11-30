/-
Copyright (c) 2025 Ben Joffe
SPDX-License-Identifier: BSL-1.0
-/
module

public import Silmaril.Numeric.BenJoffeFastDate64.Thms

/-!
# Article 3's Int32 benchmark header

The [pinned C++ source](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_fast64.hpp)
takes signed Unix epoch days. This model uses C++20 integral conversion on
targets where `uint32_t` arithmetic stays unsigned at 32 bits and `uint128_t`
has native unsigned 128-bit semantics. The profile selects the source's
preprocessor branch.
-/

@[expose] public section

namespace Silmaril.Numeric.BenJoffeFast64Int32

open Gregorian (CivilDate)
open BenJoffeFastDate64 (Profile centuryMultiplier yearMultiplier dayMultiplier mulWide64 high64)

def eras : Int := 14704
def dayShift : Int := 146097 * eras - 719469
def yearShift : Int := 400 * eras - 1
def minExactDay : Int := -2147476476

/-- The subtraction is completed in UInt32 before initializing the UInt64
destination. The input contributes its low 32 bits by unsigned conversion. -/
def reverseWord (day : BitVec 32) : BitVec 32 := BitVec.ofInt 32 dayShift - day

/-- The epoch day represented by the source's reverse count. -/
def effectiveDay (day : BitVec 32) : Int :=
  day.toInt + (if day.toInt < minExactDay then 4294967296 else 0)

/-- The remaining UInt32 stages and final C++20 conversion to a signed year. -/
def finishWord (profile : Profile) (yrs ypt : BitVec 32) : CivilDate :=
  let early := ypt < BitVec.ofInt 32 (3952 * profile.scale)
  let shift := if profile = .other ∧ early
    then BitVec.ofInt 32 (5980 * profile.scale) else BitVec.ofInt 32 (30556 * profile.scale)
  let n := (yrs % 4) * BitVec.ofInt 32 (16 * profile.scale) + shift - ypt
  let width := BitVec.ofInt 32 (2048 * profile.scale)
  let m := n / width
  let d := (high64 (mulWide64 (BitVec.ofInt 64 (dayMultiplier profile))
    ((n % width).setWidth 64))).setWidth 32
  let bump := if profile = .arm then 12 < m else early
  let month := if profile = .arm ∧ bump then m - 12 else m
  ⟨(yrs + (if bump then 1 else 0)).toInt, month.toNat, (d + 1).toNat⟩

/-- The C++20 `to_date` word operations. -/
def decodeWord (profile : Profile) (day : BitVec 32) : CivilDate :=
  let rev := (reverseWord day).setWidth 64
  let cen := high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier) rev)
  let jul := rev - cen / 4 + cen
  let num := mulWide64 (BitVec.ofInt 64 yearMultiplier) jul
  let yrs := BitVec.ofInt 32 yearShift - (high64 num).setWidth 32
  let low := num.setWidth 64
  let ypt := (high64 (mulWide64 (BitVec.ofInt 64 (24451 * profile.scale)) low)).setWidth 32
  finishWord profile yrs ypt

/-- Gregorian readback minus the signed source input, if the fields are valid. -/
def observedError (profile : Profile) (day : BitVec 32) : Option Int :=
  (decodeWord profile day).toEpochDay?.map (· - day.toInt)

/-- The actual inverse word operations, with the arguments converted to their
declared types. Correctness requires the two signed source expressions to be
representable. The word model uses their low bits. -/
def encodeWord (date : CivilDate) : BitVec 32 :=
  let year := BitVec.ofInt 32 date.year
  let month := BitVec.ofNat 32 date.month
  let day := BitVec.ofNat 32 date.day
  let bump := month ≤ 2
  let yrs := BitVec.ofInt 32 (year.toInt + 5880000) - (if bump then 1 else 0)
  let cen := yrs / 100
  let shift := if bump then (8829 : Int) else -2919
  let yearDays := yrs * 365 + yrs / 4 - cen + cen / 4
  let monthDays := BitVec.ofInt 32 (979 * month.toInt + shift) / 32
  yearDays + monthDays + day - 2148345369

/-- The signed year bias is representable and the biased March year is
nonnegative. Valid civil fields give the bounds for the signed month formula. -/
def EncodeYearInRange (date : CivilDate) : Prop :=
  0 ≤ date.year + 5880000 - (if date.month ≤ 2 then 1 else 0) ∧
    date.year + 5880000 ≤ 2147483647

end Silmaril.Numeric.BenJoffeFast64Int32
