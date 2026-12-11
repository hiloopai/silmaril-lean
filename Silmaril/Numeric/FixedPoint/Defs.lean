module

public import Silmaril.Numeric.Integer
public import Silmaril.Numeric.Ieee754.Flags.Grid
public import Silmaril.Numeric.Exact.Defs

/-! # Binary fixed-point words

A format fixes the width, signedness and binary point. In Qm.n, m includes
the sign bit. Rescaling rounds once on the destination grid before applying
the chosen integer overflow policy.
-/

@[expose] public section

namespace Silmaril.Numeric.FixedPoint

/-- The sign bit, when present, lies to the left of the binary point. -/
structure Format where
  storage : IntFormat
  fracBits : Nat
  fits : fracBits + (if storage.signedness = .signed then 1 else 0) ≤ storage.width
  deriving DecidableEq, Repr

namespace Format

abbrev q1_15 : Format := ⟨.i16, 15, by decide⟩
abbrev q1_31 : Format := ⟨.i32, 31, by decide⟩
abbrev uq0_8 : Format := ⟨.u8, 8, by decide⟩

/-- The distance between successive grid points. -/
def step (F : Format) : ℚ := 2 ^ (-(F.fracBits : ℤ))

/-- Unbounded destination coefficient, before any range check or narrowing. -/
def roundedRaw (F : Format) (mode : Ieee754.RoundingMode) (q : ℚ) : Int :=
  Ieee754.FlagSpec.roundInt mode (q / F.step)

end Format

/-- Keep the scale in the type even when two formats share the same storage. -/
structure Number (F : Format) where
  word : Integer F.storage
  deriving DecidableEq, Repr

namespace Number

variable {F : Format}

/-- Interpret the stored bits as unsigned or two's complement. -/
def raw (x : Number F) : Int := x.word.toInt

def toRat (x : Number F) : ℚ := x.raw * F.step

def toDyadic (x : Number F) : Exact.Dyadic :=
  Exact.Dyadic.ofScaled x.raw (-(F.fracBits : ℤ))

def toReal (x : Number F) : ℝ := x.toRat

/-- Checked coefficient encoding. -/
def ofRaw? (F : Format) (r : Int) : Option (Number F) :=
  (Integer.ofInt? F.storage r).map Number.mk

/-- Keep the low bits, reducing modulo the word size. -/
def ofRawWrapping (F : Format) (r : Int) : Number F :=
  ⟨Integer.ofIntWrapping F.storage r⟩

/-- Clamp the coefficient to the inclusive storage bounds. -/
def ofRawSaturating (F : Format) (r : Int) : Number F :=
  ⟨Integer.ofIntSaturating F.storage r⟩

/-- Exact encoding rejects off-grid rationals as well as out-of-range coefficients. -/
def ofRat? (F : Format) (q : ℚ) : Option (Number F) :=
  let r := ⌊q / F.step⌋
  if (r : ℚ) * F.step = q then ofRaw? F r else none

/-- Round an arbitrary rational once, checking the resulting coefficient. -/
def round? (G : Format) (mode : Ieee754.RoundingMode) (q : ℚ) : Option (Number G) :=
  ofRaw? G (G.roundedRaw mode q)

/-- Allow a signed mantissa so the sign is applied before rounding and range checking. -/
def ofScientific? (G : Format) (mode : Ieee754.RoundingMode) (m e : Int) : Option (Number G) :=
  round? G mode (Exact.Decimal.ofScaled m e).toRat

/-- Lean supplies an unsigned mantissa and the sign of the exponent.
Nearest-even is the literal default. Overflow remains observable. -/
instance : OfScientific (Option (Number F)) where
  ofScientific m negExp e := ofScientific? F .nearestTiesToEven m (if negExp then -(e : ℤ) else e)

/-- Round to the destination grid and reject overflow. -/
def rescale? (x : Number F) (G : Format) (mode : Ieee754.RoundingMode) : Option (Number G) :=
  round? G mode x.toRat

def rescaleWrapping (x : Number F) (G : Format) (mode : Ieee754.RoundingMode) : Number G :=
  ofRawWrapping G (G.roundedRaw mode x.toRat)

def rescaleSaturating (x : Number F) (G : Format) (mode : Ieee754.RoundingMode) : Number G :=
  ofRawSaturating G (G.roundedRaw mode x.toRat)

end Number
end Silmaril.Numeric.FixedPoint
