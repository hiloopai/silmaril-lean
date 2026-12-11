module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Defs

/-! Packed binary64 error-free product transforms. -/

@[expose] public section

namespace Silmaril.Numeric.EFT.Product

open Ieee754

/-- Dekker's splitter for 53 significant bits, 2^27 + 1. -/
def splitter : Binary64 := 134217729

/-- Four separately rounded operations. The low part may have the opposite sign. -/
def split (a : Binary64) : DoubleDouble :=
  let c := splitter * a
  let big := c - a
  let hi := c - big
  ⟨hi, a - hi⟩

/-- TwoProduct with separate nearest-even multiplications and subtractions.
The correction consumes the high product first and the low product last. -/
def twoProd (a b : Binary64) : DoubleDouble :=
  let p := a * b
  let x := split a
  let y := split b
  let err₁ := p - x.hi * y.hi
  let err₂ := err₁ - x.lo * y.hi
  let err₃ := err₂ - x.hi * y.lo
  ⟨p, x.lo * y.lo - err₃⟩

/-- One rounded product followed by an explicitly fused correction. -/
def twoProdFma (a b : Binary64) : DoubleDouble :=
  let p := a * b
  ⟨p, Binary.fma a b (-p)⟩

/-- An integer multiple of the specified power of two, including zero. -/
def Multiple (e : ℤ) (x : ℚ) : Prop := ∃ k : ℤ, x = k * (2 : ℚ) ^ e

/-- A signed 53-bit significand at quantum 2^e. The exponent is that of the
least bit. -/
def Significand (e : ℤ) (x : ℚ) : Prop :=
  Multiple e x ∧ 2 ^ 52 * (2 : ℚ) ^ e ≤ |x| ∧ |x| ≤ (2 ^ 53 - 1) * (2 : ℚ) ^ e

end Silmaril.Numeric.EFT.Product
