module

public import Silmaril.Numeric.Approx.Core.Defs

/-!
# Posit Standard (2022), §§2–3.3 and 5.3

Decode the *original* bits, including on the negative branch. The exponent
field always has two positions. Missing low bits are zero.
-/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeIII

/-- Every word of a valid width is an encoding, including NaR. -/
structure Posit (n : Nat) where
  bits : BitVec n
  valid : 2 ≤ n
  deriving DecidableEq

/-- Regime and the explicit bits after its terminator, in reading order. -/
structure Fields where
  regime : Int
  suffixBits : Nat
  suffix : Nat
  deriving DecidableEq, Repr

namespace Fields

/-- Read the remaining bits after the initial regime bit. At exhaustion
the terminator and all subsequent fields are absent. -/
def scan (ones : Bool) : Nat → Nat → Fields
  | 0, _ => ⟨if ones then 0 else -1, 0, 0⟩
  | b + 1, u =>
    if u < 2 ^ b then
      if ones then ⟨0, b, u⟩
      else
        let f := scan false b u
        { f with regime := f.regime - 1 }
    else
      if ones then
        let f := scan true b (u - 2 ^ b)
        { f with regime := f.regime + 1 }
      else ⟨-1, b, u - 2 ^ b⟩

/-- Read a payload of width `b + 1`, starting with the first regime bit. -/
def read (b u : Nat) : Fields :=
  if u < 2 ^ b then scan false b u else scan true b (u - 2 ^ b)

def runLength (f : Fields) : Nat :=
  if f.regime < 0 then (-f.regime).toNat else f.regime.toNat + 1

def fractionBits (f : Fields) : Nat := f.suffixBits - 2

/-- The sole remaining exponent bit, when present, occupies the high position. -/
def exponent (f : Fields) : Nat :=
  f.suffix / 2 ^ f.fractionBits * 2 ^ (2 - f.suffixBits)

def numerator (f : Fields) : Nat := f.suffix % 2 ^ f.fractionBits

def fraction (f : Fields) : ℚ := f.numerator / (2 : ℚ) ^ f.fractionBits

def scale (f : Fields) (negative : Bool) : Int :=
  let t := 4 * f.regime + f.exponent
  if negative then -(t + 1) else t

/-- Exact scaled-integer form of the signed significand times the power of two. -/
def value (f : Fields) (negative : Bool) : Dyadic :=
  let implicitValue : Int := if negative then -2 else 1
  Exact.Dyadic.ofScaled (implicitValue * 2 ^ f.fractionBits + f.numerator)
    (f.scale negative - f.fractionBits)

end Fields

namespace Posit

variable {n : Nat}

/-- Checked unsigned input. Reject invalid widths and overflow before constructing the word. -/
def ofNat? (n u : Nat) : Option (Posit n) :=
  if h : 2 ≤ n ∧ u < 2 ^ n then some ⟨BitVec.ofNat n u, h.1⟩ else none

def zero (h : 2 ≤ n) : Posit n := ⟨0, h⟩

def nar (h : 2 ≤ n) : Posit n := ⟨BitVec.ofNat n (2 ^ (n - 1)), h⟩

def signBit (p : Posit n) : Bool := decide (2 ^ (n - 1) ≤ p.bits.toNat)

def payload (p : Posit n) : Nat :=
  if p.signBit then p.bits.toNat - 2 ^ (n - 1) else p.bits.toNat

/-- These fields contribute to the value only for nonzero payloads. -/
def fields (p : Posit n) : Fields := Fields.read (n - 2) p.payload

/-- `none` represents NaR. Zero has neither an implicit significand nor a sign. -/
def decode (p : Posit n) : Option Dyadic :=
  if p.payload = 0 then if p.signBit then none else some 0
  else some (p.fields.value p.signBit)

/-- Exact conversion to a wider format by appending low zero bits (§6.1). -/
def widen (p : Posit n) (k : Nat) : Posit (n + k) :=
  ⟨BitVec.ofNat (n + k) (p.bits.toNat * 2 ^ k), by have := p.valid; omega⟩

/-- Same-precision comparison of the signed encodings (§5.3), including NaR. -/
def nativeCompare (p q : Posit n) : Ordering := compare p.bits.toInt q.bits.toInt

/-- For shared numeric observations alone, NaR maps to the unordered case.
This does not change the native comparison. -/
def asGeneral (p : Posit n) : Approx.General Dyadic :=
  match p.decode with
  | none => .nan
  | some x => .num (Approx.Extended.finite x)

instance : Approx.GeneralView (Posit n) := ⟨fun p => Approx.toValue p.asGeneral⟩

/-- Lift any coherent exact view of dyadics, including rationals and finite decimals. -/
instance {κ : Type*} [Approx.RealView κ] [Approx.ExactView Dyadic κ] :
    Approx.GeneralExactView (Posit n) κ where
  toGeneralExact p := Approx.toGeneralExact p.asGeneral
  coherent p := Approx.GeneralExactView.coherent (κ := κ) p.asGeneral

end Posit
end Silmaril.Numeric.Unum.TypeIII
