module

public import Silmaril.Numeric.Gregorian.Joffe.Defs

/-!
# Joffe's L1 table and Appendix A bucket widths

* [L1 benchmark header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_article_2_l1.hpp),
  SHA-256 `8b880e2879c6326a95e908186a3b5d664eb0480e9862f23355e0559380e6bdf0`.
* Ben Joffe, [A New Faster Overflow–Safe Date Algorithm, Appendix A](https://www.benjoffe.com/safe-date#appendix-a).
* The month/day decoder is the Neri–Schneider affine map used in Article 1.
  See [Euclidean affine functions and their application to calendar algorithms](https://doi.org/10.1002/spe.3172).

The input is a signed Unix epoch day with astronomical years. The word models
use the C++20 profile with 32-bit `int` and `unsigned int`. They observe the
signed year and unsigned one-based month and day. Both use the existing
Julian Map. The shared source inverse is modeled by `Joffe.encodeWord`.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.JoffeBuckets

open Joffe.Internal

namespace Internal

/-- Decode March-origin days and subtract a whole-cycle year displacement. -/
def march (days yearShift : Int) : CivilDate :=
  let f := julianMap (4 * days + 3)
  ⟨f.years - yearShift + f.bump, f.month.toNat, f.day.toNat⟩

/-- The unsigned year calculation followed by the C++20 signed conversion. -/
def observeWord (f : Fields UInt32) (year : UInt32) : CivilDate :=
  ⟨year.toInt32.toInt, f.month.toNat, f.day.toNat⟩

end Internal

/-- The literal signed table in the L1 header, with day entries followed by year entries. -/
def l1Offsets : Vector Int32 16 :=
  #v[719468, -536040910, -1072801288, -1609561666, -2147206316, 1611000602, 1074240224,
     537479846, 0, -1469600, -2939200, -4408800, 5878400, 4408800, 2939200, 1469600]

def l1DayOffset (bucket : Fin 8) : Int32 :=
  l1Offsets.get (bucket.castLE (by decide))

def l1YearOffset (bucket : Fin 8) : Int32 :=
  l1Offsets.get (bucket.addNat 8)

/-- The L1 index is the top three bits of the unsigned representation of the input. -/
def l1Bucket (day : Int) : Int :=
  day % 4294967296 / 536870912

/-- Rotate the raw index into signed-day order, then count eras from index 4 in that order. -/
def l1EraShift (bucket : Int) : Int :=
  3674 * (4 - (bucket + 4) % 8)

def l1BucketWord (day : Int32) : Fin 8 :=
  Fin.ofNat 8 (day.toUInt32 >>> 29).toNat

/-- L1 over integers. The day displacement is lifted out of its signed table representation. -/
def l1 (day : Int) : CivilDate :=
  let eras := l1EraShift (l1Bucket day)
  Internal.march (day + 719468 + 146097 * eras) (400 * eras)

/-- The L1 header. Both signed table loads are converted to unsigned before arithmetic.
    In particular, the mixed `dayNumber + d_off` addition is unsigned. -/
def l1Word (day : Int32) : CivilDate :=
  let bucket := l1BucketWord day
  let days := day.toUInt32 + (l1DayOffset bucket).toUInt32
  let f := julianMapWord (days * 4 + 3)
  Internal.observeWord f (f.years - (l1YearOffset bucket).toUInt32 + f.bump)

/-- The Appendix A family uses the default Article 2 bias and power-of-two bucket reduction.
    The shift count is strictly less than the C++ unsigned operand width. -/
def bucketSize (bits : Fin 32) : Int := 2 ^ bits.val

def erasPerBucket (bits : Fin 32) : Int := bucketSize bits / 146097

def bucketCount (bits : Fin 32) : Int := 4294967296 / bucketSize bits

def bucketRemainder (bits : Fin 32) : Int := bucketSize bits % 146097

/-- The actual maximum March day for the Article 2 alignment of 131235 days. -/
def maxMarchDay (bits : Fin 32) : Int :=
  (bucketCount bits - 1) * bucketRemainder bits + bucketSize bits - 1 + 131235

/-- The Appendix A table's maximum day column uses 719468 in its padding formula. -/
def appendixTableMax (bits : Fin 32) : Int :=
  (bucketCount bits - 1) * bucketRemainder bits + 146097 * erasPerBucket bits - 1 + 719468

def appendix (bits : Fin 32) (day : Int) : CivilDate :=
  let u := day + 2147483648
  let eras := u / bucketSize bits * erasPerBucket bits
  Internal.march (u - 146097 * eras + 131235) (5878000 - 400 * eras)

/-- Specialize the Article 2 source expressions to the Appendix A shift and strides.
    The initial signed sum is wide and the quarter-day alignment is fused. -/
def appendixWord (bits : Fin 32) (day : Int32) : CivilDate :=
  let u := (day.toInt64 + 2147483648).toUInt64.toUInt32
  let bucket := u >>> UInt32.ofNat bits.val
  let days := u - UInt32.ofInt (146097 * erasPerBucket bits) * bucket
  let f := julianMapWord (days * 4 + 524943)
  Internal.observeWord f (f.years + bucket * UInt32.ofInt (400 * erasPerBucket bits) + f.bump - 5878000)

end Silmaril.Numeric.Gregorian.JoffeBuckets
