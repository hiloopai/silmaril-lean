module

public import Silmaril.Numeric.DayIndex.Defs

/-! # Fast weekday arithmetic on Unix epoch days

The source parameter `rd` counts days from 1970-01-01 for these profiles.
Integer expressions model word operations by reduction modulo the word size.
Division by a positive power of two models a right shift, with floor division
for signed inputs. Signed C++ remainder uses `Int.tmod`.
-/

@[expose] public section

namespace Silmaril.Numeric.FastWeekday

inductive Encoding where
  | sundayZero
  | iso
  deriving DecidableEq, Repr

def Encoding.firstCode : Encoding → Int
  | .sundayZero => 0
  | .iso => 1

/-- The offset added to the Unix day before taking its nonnegative remainder. -/
def Encoding.epochShift : Encoding → Int
  | .sundayZero => 4
  | .iso => 3

def Encoding.code (encoding : Encoding) (day : DayIndex) : Int :=
  (day + encoding.epochShift) % 7 + encoding.firstCode

/-- Observe a source code on the ISO scale. The unused three-bit code is rejected. -/
def Encoding.toISO? (encoding : Encoding) (code : Int) : Option Int :=
  match encoding with
  | .sundayZero => if 0 ≤ code ∧ code ≤ 6 then some (if code = 0 then 7 else code) else none
  | .iso => if 1 ≤ code ∧ code ≤ 7 then some code else none

structure InputRange where
  lower : Int
  upper : Int
  deriving Repr

def InputRange.Contains (range : InputRange) (day : DayIndex) : Prop :=
  range.lower ≤ day ∧ day ≤ range.upper

def int16Range : InputRange := ⟨-32768, 32767⟩
def int32Range : InputRange := ⟨-2147483648, 2147483647⟩
def int64Range : InputRange := ⟨-9223372036854775808, 9223372036854775807⟩
/-- The Int32 inputs for which the source's selected signed addition fits.
    Used by Hinnant and the hand-compiled Neri32 entry point. -/
def int32AddFourRange : InputRange := ⟨-2147483648, 2147483643⟩

def simple (encoding : Encoding) (day : DayIndex) : Int :=
  (day.tmod 7 + 7 + encoding.epochShift).tmod 7 + encoding.firstCode

def hinnant32 (day : DayIndex) : Int :=
  if -4 ≤ day then (day + 4).tmod 7 else (day + 5).tmod 7 + 6

def neriInput32 (day : DayIndex) : Int :=
  (day + if 0 ≤ day then 4 else 0) % 2^32

def neri32 (day : DayIndex) : Int := neriInput32 day % 7

/-- Article expression on a genuine signed 64-bit input. -/
def neri64 (day : DayIndex) : Int :=
  ((day + if 0 ≤ day then 4 else -5) % 2^64) % 7

/-- The pinned `weekday_neri64` takes `int32_t` and sign-extends its argument. -/
def neri64Harness (day : Int32) : Int := neri64 day.toInt

/-- The hand-compiled quotient and remainder on the UInt32 intermediate.
    Its preparation models the initial addition after reduction to UInt32. -/
def neri32Compiled (day : DayIndex) : Int :=
  let n := neriInput32 day
  let estimate := n * 613566757 / 2^32
  let quotient := ((n - estimate) / 2 + estimate) / 4
  n - quotient * 7

/-- Reduce to the low word and extract its three high bits.
    Each of the eight buckets has size `bucket`. -/
def topThree (bucket value : Int) : Int :=
  value % (8 * bucket) / bucket

def mulAdd (bucket multiplier bias correction : Int) (day : DayIndex) : Int :=
  topThree bucket (multiplier * day + bias + correction)

inductive Generated32 where
  | narrow
  | widen
  | v1
  | medium
  | v2
  | v3
  deriving DecidableEq, Repr

/-- Inclusive guards for the Unix-epoch, signed Int32 symbols in the pinned header. -/
def Generated32.inputRange : Generated32 → Encoding → InputRange
  | .narrow, .sundayZero => ⟨-89434796, 89522175⟩
  | .narrow, .iso => ⟨-89478489, 89478489⟩
  | .medium, .sundayZero => ⟨-537133055, 536608774⟩
  | .medium, .iso => ⟨-536870911, 536870918⟩
  | _, _ => int32Range

/-- The generated V3 low and high halves of a wrapping UInt64 product. -/
def v3Unsigned (bias : Int) (day : DayIndex) : Int :=
  let product := (day * 613566756) % 2^64
  topThree (2^29) (product % 2^32 + 4 * (product / 2^32) + bias)

/-- The C++20 signed Int32 value of `((4 << 16) / 7) << 16`. -/
def v2IsoMultiplier : Int := -1840709632

/-- The generated Unix-epoch formulas. -/
def Generated32.run (variant : Generated32) (encoding : Encoding) (day : DayIndex) : Int :=
  let bias := if encoding = .sundayZero then 0x94920000 else 0x90000000
  let shiftBias := if encoding = .sundayZero then 0x95000000 else 0x90000000
  match variant with
  | .narrow => mulAdd (2^29) 613566757 bias 0 day
  | .widen =>
    mulAdd (2^61) 0x2492492493000000
      (if encoding = .sundayZero then 0x9400000000000000 else 0x9000000000000000) 0 day
  | .v1 => mulAdd (2^29) 613566756 shiftBias (day / 2 + day / 16) day
  | .medium => mulAdd (2^29) 613566756 bias (day / 2) day
  | .v2 =>
    let correction := if encoding = .sundayZero then -1840700268 else v2IsoMultiplier
    -- The Sunday-zero bias is the UInt32 conversion of the signed correction.
    let bias := if encoding = .sundayZero then 0x92492494 else 0x90000000
    mulAdd (2^29) 613566757 bias (day * correction / 2^32) day
  | .v3 => v3Unsigned shiftBias day

/-- The article's ARM V2 listing takes the high half with a logical shift.
    The final W-register observation reduces the sum to 32 bits. -/
def v2Arm (day : DayIndex) : Int :=
  let product := (day * -1840700268) % 2^64
  mulAdd (2^29) 613566757 0x92492494 (product / 2^32) day

/-- Signed product halves as used by the opening x86 V3 listing. -/
def v3Signed (bias : Int) (day : DayIndex) : Int :=
  let product := day * 613566756
  topThree (2^29) (product % 2^32 + 4 * (product / 2^32) + bias)

def v3X86 (day : DayIndex) : Int := v3Signed 0x93000000 day

def narrow64Range : Encoding → InputRange
  | .sundayZero => ⟨-230471710930685136, 230696890912053658⟩
  | .iso => ⟨-230584300921369397, 230584300921369397⟩

def narrow64 (encoding : Encoding) (day : DayIndex) : Int :=
  mulAdd (2^61) 2635249153387078803
    (if encoding = .sundayZero then 0x9492000000000000 else 0x9000000000000000) 0 day

def v1_64 (encoding : Encoding) (day : DayIndex) : Int :=
  mulAdd (2^61) 2635249153387078802
    (if encoding = .sundayZero then 0x9400000000000000 else 0x9000000000000000)
    (day / 4 + day / 32) day

inductive SparksWidth where
  | bits16
  | bits32
  | bits64
  deriving DecidableEq, Repr

def SparksWidth.inputRange : SparksWidth → InputRange
  | .bits16 => int16Range
  | .bits32 => int32Range
  | .bits64 => int64Range

def SparksWidth.run (width : SparksWidth) (day : DayIndex) : Int :=
  match width with
  | .bits16 => mulAdd (2^13) 9362 0x9400 (9 * (day / 32)) day
  | .bits32 => mulAdd (2^29) 613566756 0x94000000 (9 * (day / 16)) day
  | .bits64 => mulAdd (2^61) 2635249153387078802 0x9400000000000000 (9 * (day / 32)) day

def firstAttempt (day : DayIndex) : Int :=
  let n := (day + if 0 ≤ day then 4 else 9 * 2^28) % 2^32
  let quotient := n * 2454267027 / 2^34
  (n + quotient) % 8

end Silmaril.Numeric.FastWeekday
