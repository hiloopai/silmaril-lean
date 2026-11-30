module

public import Silmaril.Numeric.Gregorian.Defs
public import Init.Data.SInt

/-!
# Joffe's 32-bit Julian Map and default bucket decoder

The epoch is 1970-01-01 and years use astronomical numbering. The word models
follow C++20 with 32-bit `int` and `unsigned int` and a signed type of at least
64 bits for the decimal literal `2147483648`. `Int64` models that wider sum.

* [Article 1](https://www.benjoffe.com/fast-date#algorithm) and [pinned header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_article_1.hpp)
  (SHA-256 `7f1028b44c18275468eee938e54e58fabb0d158a3f2f132ee13ccb5a124e926e`).
* [Article 2](https://www.benjoffe.com/safe-date#algorithm) and [pinned default header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_article_2.hpp)
  (SHA-256 `cc84f051eaa6ab5e70c8254d1f665606f7412125cbdd04fc710d132a1bd1ebd4`).
* The month arithmetic follows Cassio Neri and Lorenz Schneider,
  [*Euclidean affine functions and their application to calendar algorithms*](https://doi.org/10.1002/spe.3172).
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.Joffe

namespace Internal

/-- The March year, January/February carry, and one-based civil fields. -/
structure Fields (α : Type) where
  years : α
  bump : α
  month : α
  day : α

def julianMap (q : Int) : Fields Int :=
  let c := q / 146097
  let j := q - 4 * (c / 4) + 4 * c
  let years := j / 1461
  let ordinal := j % 1461 / 4
  let n := 2141 * ordinal + 197913
  let m := n / 65536
  let d := n % 65536 / 2141 + 1
  if ordinal ≥ 306 then ⟨years, 1, m - 12, d⟩ else ⟨years, 0, m, d⟩

def julianMapWord (q : UInt32) : Fields UInt32 :=
  let c := q / 146097
  let j := q - (c &&& (~~~(3 : UInt32))) + c * 4
  let years := j / 1461
  let ordinal := j % 1461 / 4
  let n := ordinal * 2141 + 197913
  let m := n / 65536
  let d := n % 65536 / 2141 + 1
  if ordinal ≥ 306 then ⟨years, 1, m - 12, d⟩ else ⟨years, 0, m, d⟩

end Internal

open Silmaril.Numeric.Gregorian.Joffe.Internal

/-- Article 1 over integers. The narrow source interval is
    `[-12699422, 1061020353]` inclusive. -/
def article1 (day : Int) : CivilDate :=
  let f := julianMap (4 * (day + 12699422) + 3)
  ⟨f.years - 32800 + f.bump, f.month.toNat, f.day.toNat⟩

/-- Article 1 with source-width arithmetic. The final year is a signed
    interpretation of an unsigned residue, including when the year is negative. -/
def article1Word (day : Int32) : CivilDate :=
  let d0 := day.toUInt32 + 12699422
  let f := julianMapWord (d0 * 4 + 3)
  let year := (f.years - 32800 + f.bump).toInt32
  ⟨year.toInt, f.month.toNat, f.day.toNat⟩

/-- Article 2's default `2^20` bucket reduction over integers, with full signed
    Int32 input interval `[-2147483648, 2147483647]` inclusive. -/
def article2 (day : Int) : CivilDate :=
  let u := day + 2147483648
  let b := u / 1048576
  let days := u - 1022679 * b
  let f := julianMap (4 * days + 524943)
  ⟨f.years + 2800 * b + f.bump - 5878000, f.month.toNat, f.day.toNat⟩

/-- Article 2's default bucket reduction with the source's logical shift,
    mixed widths, and signed interpretation of the final unsigned year. -/
def article2Word (day : Int32) : CivilDate :=
  let u := (day.toInt64 + 2147483648).toUInt64.toUInt32
  let b := u >>> 20
  let days := u - 1022679 * b
  let f := julianMapWord (days * 4 + 524943)
  let year := (f.years + b * 2800 + f.bump - 5878000).toInt32
  ⟨year.toInt, f.month.toNat, f.day.toNat⟩

/-- The shared inverse in the Article 1 and 2 headers, over integers. -/
def encode (date : CivilDate) : Int :=
  let bump := date.month ≤ 2
  let y := date.year + 5880000 - (if bump then 1 else 0)
  let c := y / 100
  let shift := if bump then 8829 else -2919
  let yearDays := y * 365 + y / 4 - c + c / 4
  let monthDays := (979 * (date.month : Int) + shift) / 32
  yearDays + monthDays + date.day - 2148345369

/-- The shared source inverse. The signed bias and month expression precede
    conversion to unsigned; the final subtraction is interpreted modulo `2^32`. -/
def encodeWord (year : Int32) (month day : UInt32) : Int32 :=
  let bump := month ≤ 2
  let y := (year + 5880000).toUInt32 - (if bump then 1 else 0)
  let c := y / 100
  let shift : Int32 := if bump then 8829 else -2919
  let yearDays := y * 365 + y / 4 - c + c / 4
  let monthDays := (979 * month.toInt32 + shift).toUInt32 / 32
  (yearDays + monthDays + day - 2148345369).toInt32

end Silmaril.Numeric.Gregorian.Joffe
