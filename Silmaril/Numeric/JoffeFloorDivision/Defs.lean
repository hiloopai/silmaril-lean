module

public import Init.Data.BitVec.Basic

/-!
# Signed floor division by 86400

Word operations from Ben Joffe's [Faster Floor Division]
(https://www.benjoffe.com/fast-floordiv), with the positive-divisor XOR
parameters from the pinned fastdiv implementation. The input and quotient
are signed 64-bit values. The divisor is fixed at the nominal seconds per day.
-/

@[expose] public section

namespace Silmaril.Numeric.JoffeFloorDivision

/-- Article floor-quotient implementations specialized to 86400. -/
inductive Profile where
  | remainderCorrection
  | productCorrection
  | signedDivisorCorrection
  | granlundMontgomery
  | xor
  | robisonV1
  | robisonV2
  | signSelected
  deriving DecidableEq, Repr

/-- Ordinary C++ division, which truncates toward zero. -/
def truncated (x : BitVec 64) : BitVec 64 :=
  x.sdiv 86400

/-- The article's multiply-and-shift pseudocode for ordinary C++ division. -/
def truncatedMulShift (x : BitVec 64) : BitVec 64 :=
  let m : BitVec 64 := 1749024623285053783
  let wide := x.signExtend 128 * m.signExtend 128
  (wide.sshiftRight 77).setWidth 64 + x.ushiftRight 63

/-- Signed floor quotient, using the operations and widths of each source profile. -/
def quotient (profile : Profile) (x : BitVec 64) : BitVec 64 :=
  match profile with
  | .remainderCorrection =>
    truncated x - (if (x.srem 86400).slt 0 then 1 else 0)
  | .productCorrection =>
    let q := truncated x
    q - (if x.slt (q * 86400) then 1 else 0)
  | .signedDivisorCorrection =>
    let r := x.srem 86400
    truncated x - (if (r != 0) && (x ^^^ 86400).slt 0 then 1 else 0)
  | .granlundMontgomery =>
    let negative : BitVec 64 := if x.slt 0 then 1 else 0
    (x + negative).sdiv 86400 - negative
  | .xor =>
    let s := x.sshiftRight 63
    let a := (x ^^^ s).setWidth 128
    let wide := a * 1749024623285053783
    (wide.ushiftRight 77).setWidth 64 ^^^ s
  | .robisonV1 =>
    let a : BitVec 64 := -4454547087429121353
    let b := (0x6117 : BitVec 64) <<< (48 : Nat)
    let w := x.signExtend 128 * a.signExtend 128
    let hi := ((w + b.signExtend 128).sshiftRight 64).setWidth 64
    (hi + x).sshiftRight 16
  | .robisonV2 =>
    let a : BitVec 64 := -4454547087429121353
    let b := (0x6117 : BitVec 64) <<< (48 : Nat)
    let w := x.signExtend 128 * a.signExtend 128
    let lo := w.setWidth 64
    let hi := (w.sshiftRight 64).setWidth 64 + x
    (hi + (if (lo + b).ult lo then 1 else 0)).sshiftRight 16
  | .signSelected =>
    let m : BitVec 64 := 6996098493140215132 + x.sshiftRight 63
    let wide := x.signExtend 128 * m.signExtend 128
    (wide.sshiftRight 79).setWidth 64

/-- Subtract the floor quotient times 86400 in signed 128-bit arithmetic.
The result fits in a signed 64-bit word over the entire input domain. -/
def dayRemainder (profile : Profile) (x : BitVec 64) : BitVec 64 :=
  (x.signExtend 128 - (quotient profile x).signExtend 128 * 86400).setWidth 64

end Silmaril.Numeric.JoffeFloorDivision
