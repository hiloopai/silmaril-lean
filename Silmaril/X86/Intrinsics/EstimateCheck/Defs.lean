module

public import Silmaril.X86.Intrinsics.Estimate.Defs

/-! Executable candidates and sufficient accuracy checks for ordinary estimates. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Estimate

open Numeric.Ieee754

variable {F : Std.Interchange}

/-- Use successive binary64 square roots of 2 for the set fractional bits. -/
def fractionalPower (budget : Nat) (fraction : ℚ) (base acc : Binary64) : Binary64 :=
  match budget with
  | 0 => acc
  | n + 1 =>
    if fraction = 0 then acc else
      let b := base.sqrt
      let f := fraction * 2
      if f < 1 then fractionalPower n f b acc
      else fractionalPower n (f - 1) b (Binary.mulWith .nearestTiesToEven acc b).value

/-- Mathematical representative for use with `eval` or `run`. The ordinary
EXP2 branch uses the first 32 fractional bits, then scales and converts. -/
def representative (op : Op) (x : Binary F) : Binary F :=
  match op with
  | .reciprocal _ => inverseCandidate false x
  | .reciprocalSqrt _ => inverseCandidate true x
  | .exp2 =>
    match forced op x with
    | some r => r.value
    | none =>
      match x.datum with
      | .fin neg mag =>
        let v := Std.signed neg mag
        let n := ⌊v⌋
        ((fractionalPower 32 (v - n) 2 1).scaleB n).convert
      | _ => x

/-- Strict checks suffice even for the inclusive legacy bound. The EXP2
guard limits exact integer powers, which can otherwise be enormous. -/
def checkRat (op : Op) (ε x z : ℚ) : Bool :=
  match op with
  | .reciprocal _ => decide (x ≠ 0 ∧ |z - 1 / x| < ε * |1 / x|)
  | .reciprocalSqrt _ =>
    decide (0 < x ∧ 0 ≤ z ∧ (1 - ε)^2 < z^2 * x ∧ z^2 * x < (1 + ε)^2)
  | .exp2 =>
    if x.den ≤ 32 ∧ x.num.natAbs ≤ 32768 then
      let power := (2 : ℚ) ^ x.num
      decide (0 ≤ z ∧ (1 - ε)^x.den * power < z^x.den ∧
        z^x.den < (1 + ε)^x.den * power)
    else false

/-- Supply the finished output encoding. False means uncertified. -/
def check (op : Op) (x z : Binary F) : Bool :=
  match x.datum, z.datum with
  | .fin s a, .fin t b => checkRat op (op.tolerance F) (Std.signed s a) (Std.signed t b)
  | _, _ => false

end Silmaril.X86.Intrinsics.Estimate
