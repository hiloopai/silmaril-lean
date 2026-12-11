module

public import Silmaril.Numeric.Gregorian.Joffe.Defs
public import Init.Data.BitVec.Lemmas

/-! # Ben Joffe's fast32 v2 Gregorian conversion

Derived from Ben Joffe (2026), `algorithms/benjoffe_fast32_v2.hpp` at
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602` (Boost Software License 1.0).
Source attribution, license and compiler profile are in
`docs/projects/numerics/benjoffe-fast32-v2.md`. The signed epoch is 1970-01-01.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.BenjoffeFast32V2

/-- A is active upstream. B and C select the paired settings in the comments. -/
inductive Profile where
  | a | b | c
  deriving DecidableEq, Repr

namespace Profile

def scale : Profile → Nat
  | .a => 8
  | .b => 16
  | .c => 12

def eras : Profile → Int
  | .a => 4331
  | .b => 3991
  | .c => 4022

def lower : Profile → Int
  | .a => -104612199
  | .b => -580697039
  | .c => -559287961

def upper : Profile → Int
  | .a => 103173366
  | .b => 579192475
  | .c => 557741032

def dayShift (p : Profile) : Int := 146097 * p.eras - 719469

def yearShift (p : Profile) : Int := 400 * p.eras

def monthSize (p : Profile) : Int := 2 ^ p.scale

def yearCycle (p : Profile) : Int := p.monthSize / 128

/-- Compiled value of `YPT_MUL`. -/
def yearPartMul : Profile → Int
  | .a => 3056
  | .b => 782256
  | .c => 48891

/-- Compiled value of `DAY_MUL`. -/
def dayMul : Profile → Int
  | .a => 513382809
  | .b => 2005401
  | .c => 32086425

def shift (p : Profile) (bump : Bool) : Int :=
  -(590680 * p.monthSize / 65536) + if bump then 0 else 12 * p.monthSize

def DayRange (p : Profile) (day : Int) : Prop := p.lower ≤ day ∧ day ≤ p.upper

instance (p : Profile) (day : Int) : Decidable (p.DayRange day) :=
  inferInstanceAs (Decidable (p.lower ≤ day ∧ day ≤ p.upper))

end Profile

/-- The width of `CMPTYPE` in the pinned source. -/
inductive CompareWidth where
  | w32 | w64
  deriving DecidableEq, Repr

namespace CompareWidth

def modulus : CompareWidth → Int
  | .w32 => 4294967296
  | .w64 => 18446744073709551616

end CompareWidth

namespace Internal

/-- Compiled `CEN_MUL`. -/
def centuryMul : Int := 3853261555

/-- Compiled `YRS_MUL`, with its source sign. -/
def yearMul : Int := -376287347

def u32 (x : Int) : Int := x % 4294967296

def u64 (x : Int) : Int := x % 18446744073709551616

def julian (rev : Int) : Int :=
  let century := rev * centuryMul / 140737488355328
  rev - century / 4 + century

def yearProduct (jul : Int) : Int := jul * yearMul / 32

def yearPart (p : Profile) (num : Int) : Int := u32 num * p.yearPartMul / 4294967296

def bump (p : Profile) (part : Int) : Bool := decide (10 * p.monthSize < part)

def packed (p : Profile) (year part : Int) : Int :=
  year % 4 * p.yearCycle + p.shift (bump p part) + part

end Internal

open _root_.Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Internal

/-- The unbounded decoder. The year product retains the floor introduced by the
arithmetic right shift. The low word is the Euclidean residue of that product. -/
def decode (p : Profile) (day : Int) : CivilDate :=
  let num := yearProduct (julian (p.dayShift - day))
  let year := num / 4294967296
  let part := yearPart p num
  let numerator := packed p year part
  ⟨p.yearShift + year + (if bump p part then 1 else 0),
   (numerator / p.monthSize).toNat,
   (numerator % p.monthSize * p.dayMul / 4294967296 + 1).toNat⟩

/-- C++20 word operations with a signed 32-bit input, signed 64-bit year product
and a signed 32-bit output year. The input integer denotes its signed word
through its residue. The decoder theorem supplies the representability guard. -/
def decodeCpp (p : Profile) (width : CompareWidth) (day : Int) : CivilDate :=
  let cmp := fun value => value % width.modulus
  let rev := cmp (u32 (p.dayShift - u32 day))
  let cen := cmp (u64 (rev * centuryMul) / 140737488355328)
  let jul := u32 (cmp (cmp (rev - cen / 4) + cen))
  let num := ((BitVec.ofInt 64 jul * BitVec.ofInt 64 yearMul).sshiftRight 5)
  let yrs := u32 (num.sshiftRight 32).toInt
  let low := u32 num.toInt
  let part := cmp (u64 (low * p.yearPartMul) / 4294967296)
  let next := decide (u32 (10 * p.monthSize) < part)
  let shift := cmp (p.shift next)
  let yearPhase : Int := ((yrs.toNat &&& 3 : Nat) : Int)
  let numerator := cmp (cmp (u32 (yearPhase * p.yearCycle) + shift) + part)
  let month := u32 (numerator / p.monthSize)
  let dom := u32 (u32 (u64 (numerator % p.monthSize * p.dayMul) / 4294967296) + 1)
  let year := (BitVec.ofInt 32 (cmp (u32 (p.yearShift + yrs) + if next then 1 else 0))).toInt
  ⟨year, month.toNat, dom.toNat⟩

/-- Checked source decoder for the central exact interval of the chosen settings. -/
def decodeCpp? (p : Profile) (width : CompareWidth) (day : Int) : Option CivilDate :=
  if p.DayRange day then some (decodeCpp p width day) else none

/-- Signed 32-bit representability of the epoch-day observation. -/
def FitsInt32 (day : Int) : Prop := -2147483648 ≤ day ∧ day < 2147483648

/-- The inverse uses the same arithmetic as the Article 1 and 2 headers. -/
abbrev encode := Joffe.encode

/-- The common source inverse with the v2 decoder's civil-date observation. -/
def encodeCpp (date : CivilDate) : Int :=
  (Joffe.encodeWord (Int32.ofInt date.year) (UInt32.ofNat date.month) (UInt32.ofNat date.day)).toInt

end Silmaril.Numeric.Gregorian.BenjoffeFast32V2
