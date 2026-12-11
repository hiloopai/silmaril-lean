module

public import Silmaril.Numeric.Ieee754.Defs

/-! # Common-scale rounding of packed binary coordinates -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Filter

open Silmaril.Numeric.Ieee754

variable {F : Std.Interchange}

/-- Reject the all-ones exponent, independently of the sign or payload. -/
abbrev Finite (x : Binary F) : Prop := x.fields.exp ≠ F.expMax

/-- Signed IEEE value for the specification. The predicate rejects nonfinite words. -/
def value (x : Binary F) : ℚ :=
  match x.datum with
  | .fin s m => Std.signed s m
  | _ => 0

/-- Size of a grid unit after discarding `d` low bits of the least-quantum index. -/
def step (F : Std.Interchange) (d : ℕ) : ℚ := 2 ^ ((d : ℤ) + F.fmt.qmin)

/-- Exponents zero and one share the least quantum. -/
@[inline] def shift (x : Binary F) : ℕ := x.fields.exp - 1

@[inline] def significand (x : Binary F) : ℕ :=
  if x.fields.exp = 0 then x.fields.frac else 2 ^ F.t + x.fields.frac

def withSign (neg : Bool) (n : ℕ) : ℤ := if neg then -(n : ℤ) else n

/-- Width of a finite least-quantum index, excluding the sign. -/
def indexBits (F : Std.Interchange) : ℕ := F.t + 1 + (F.expMax - 2)

/-- Full signed index in units of the least quantum. Only the fallback needs this left shift. -/
def index (x : Binary F) : ℤ :=
  withSign x.fields.sign (significand x <<< shift x)

/-- Keep at most 29 leading bits before rounding, independently for each axis. -/
@[inline] def axisShift (a b c : Binary F) : ℕ :=
  max (shift a) (max (shift b) (shift c)) + (F.t + 1 - 29)

/-- Round `m / 2^k` to nearest, ties up. One extra bit suffices even for a large exponent gap. -/
def roundMag (m k : ℕ) : ℕ := (((2 * m) >>> k) + 1) / 2

/-- Rounded coordinate in common units, ties away from zero. Requires `shift x ≤ d`. -/
@[inline] def rounded (x : Binary F) (d : ℕ) : ℤ :=
  withSign x.fields.sign (roundMag (significand x) (d - shift x))

end Silmaril.Numeric.Expansion.Filter
