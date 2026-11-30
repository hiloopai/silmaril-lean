module

public import Silmaril.Numeric.Gregorian.Defs

/-! # Ben Joffe's v1 narrow and wide 32-bit Gregorian conversions

The source arithmetic is by Ben Joffe, copyright © 2025. See
`NOTICES/fast-date-benchmarks/LICENSE` for the Boost Software License 1.0.

Models of the C++20 headers at
[`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`](https://github.com/benjoffe/fast-date-benchmarks/tree/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms).
The two source branches use the same reciprocal divisions and different
January/February adjustments. Word operations are represented by integer
residues, and the returned year is the signed observation of a 32-bit word.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.JoffeFast32

/-- The preprocessor condition in the pinned headers. -/
inductive Branch
  | arm64
  | other
  deriving DecidableEq, Repr

/-- The signed range of the source's `int32_t` day and year arguments. -/
def Int32Range (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

instance (x : Int) : Decidable (Int32Range x) :=
  inferInstanceAs (Decidable (-2147483648 ≤ x ∧ x ≤ 2147483647))

/-- The contiguous narrow decoder window, with both endpoints included. -/
def NarrowRange (day : Int) : Prop := -1062459328 ≤ day ∧ day ≤ 11260485

instance (day : Int) : Decidable (NarrowRange day) :=
  inferInstanceAs (Decidable (-1062459328 ≤ day ∧ day ≤ 11260485))

namespace Internal

def u32 (x : Int) : Int := x % 4294967296

def u64 (x : Int) : Int := x % 18446744073709551616

/-- The unique congruent integer in the signed 32-bit interval. -/
def s32 (x : Int) : Int := u32 (x + 2147483648) - 2147483648

/-- The Jan/Feb increment is applied to the backwards March year. -/
structure MonthDay where
  bump : Int
  month : Nat
  day : Nat
  deriving DecidableEq

/-- Decode the source's packed fields with the early or late Jan/Feb adjustment. -/
def monthDay (branch : Branch) (rem : Int) : MonthDay :=
  let earlyBump : Int := if rem ≤ 59 then 1 else 0
  let phase : Int := if branch = .other ∧ earlyBump = 1 then 192928 else 979360
  let packed := u32 (phase - u32 (rem * 2141))
  let month := packed / 65536
  let day := u32 (u64 ((packed % 65536) * 2006057) / 4294967296 + 1)
  let bump := if branch = .arm64 then (if 12 < month then 1 else 0) else earlyBump
  let month := if branch = .arm64 ∧ bump = 1 then u32 (month - 12) else month
  ⟨bump, month.toNat, day.toNat⟩

/-- The identical reverse-day stages of the two headers, including the UInt32
    year-start product and the three UInt64 reciprocal products. -/
def decodeBackwards (branch : Branch) (yearShift rev : Int) : CivilDate :=
  let century := u32 (u64 (rev * 3853261555) / 140737488355328)
  let julian := u32 (u32 (rev + century) - century / 4)
  let years := u32 (u64 (julian * 3010298776) / 1099511627776)
  let rem := u32 (julian - u32 (years * 1461) / 4)
  let fields := monthDay branch rem
  ⟨s32 (u32 (yearShift - years) + fields.bump), fields.month, fields.day⟩

/-- The historical fix affects just the bucket and year offsets. -/
def decodeBucketed (branch : Branch) (day dayShift yearShift : Int) : CivilDate :=
  let d0 := u32 (day + 2147483648)
  let bucket := d0 / 131072
  let rev := u32 (u32 (u32 (bucket * 146097) - d0) + dayShift)
  decodeBackwards branch (u32 (u32 (bucket * 400) - yearShift)) rev

end Internal

open _root_.Silmaril.Numeric.Gregorian.JoffeFast32.Internal

/-- The raw narrow source result for a signed 32-bit day, before civil validation.
    Defined unsigned wrap outside the proved window can produce invalid fields. -/
def decodeNarrow (branch : Branch) (day : Int) : CivilDate :=
  decodeBackwards branch 32799 (u32 (11260485 - day))

/-- The raw fixed-wide source result for a signed 32-bit day. -/
def decodeWide (branch : Branch) (day : Int) : CivilDate :=
  decodeBucketed branch day 160958 5877201

/-- The raw wide source result at the pre-fix pin `c7be042b8ca875b608ce092e20bd081d3d1e1a53`. -/
def decodeWideBeforeFix (branch : Branch) (day : Int) : CivilDate :=
  decodeBucketed branch day 14861 5877601

/-- The narrow decoder admitted on the proved window. -/
def decodeNarrow? (branch : Branch) (day : Int) : Option CivilDate :=
  if NarrowRange day then some (decodeNarrow branch day) else none

/-- The wide decoder admitted on the full signed 32-bit day range. -/
def decodeWide? (branch : Branch) (day : Int) : Option CivilDate :=
  if Int32Range day then some (decodeWide branch day) else none

/-- Select one of the four checked source profiles. -/
inductive Decoder
  | narrow (branch : Branch)
  | wide (branch : Branch)

/-- The proved input window for the selected decoder. -/
def Decoder.DayRange : Decoder → Int → Prop
  | .narrow _ => NarrowRange
  | .wide _ => Int32Range

/-- Checked source evaluation for the selected decoder. -/
def Decoder.decode? : Decoder → Int → Option CivilDate
  | .narrow branch => decodeNarrow? branch
  | .wide branch => decodeWide? branch

/-- Both headers contain the same `to_rata_die`. The guard admits valid civil
    dates with a representable input year and signed addition. Valid month and
    day fields fit UInt32 and keep the signed month product and sum in range.
    The output is the signed observation after the source's unsigned arithmetic. -/
def encodeCpp? (date : CivilDate) : Option Int :=
  if date.Valid ∧ Int32Range date.year ∧ Int32Range (date.year + 5880000) then
    let bump : Int := if date.month ≤ 2 then 1 else 0
    let years := u32 (u32 (date.year + 5880000) - bump)
    let century := years / 100
    let phase := if bump = 1 then 8829 else -2919
    let yearDays := u32 (u32 (u32 (u32 (years * 365) + years / 4) - century) + century / 4)
    let monthDays := u32 (979 * s32 date.month + phase) / 32
    some (s32 (u32 (u32 (u32 (yearDays + monthDays) + date.day) - 2148345369)))
  else none

end Silmaril.Numeric.Gregorian.JoffeFast32
