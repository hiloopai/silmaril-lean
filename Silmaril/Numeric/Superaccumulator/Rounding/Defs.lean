module

public import Silmaril.Numeric.Superaccumulator.Defs
public import Silmaril.Numeric.Ieee754.Rounding

/-! # Integer final rounding of exact binary superaccumulators -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Rounding

open Ieee754 Ieee754.Std
open Float.Model.UnpackedFloat (Sign accuracyOfFraction)

/-- Nonnegative dyadic magnitude. No normalization assumption. -/
structure Magnitude where
  coeff : Nat
  exp : Int
  deriving DecidableEq, Repr

/-- Reference interpretation only. Unused in rounding and packing. -/
def Magnitude.value (x : Magnitude) : ℚ := (x.coeff : ℚ) * 2 ^ x.exp

def Magnitude.leading (x : Magnitude) : Int := (x.coeff.log2 : Int) + x.exp

/-- Numerator and denominator in units of the target quantum. -/
def Magnitude.numAt (x : Magnitude) (q : Int) : Nat := x.coeff * 2 ^ (x.exp - q).toNat

def Magnitude.denAt (x : Magnitude) (q : Int) : Nat := 2 ^ (q - x.exp).toNat

/-- Compare binades first. Only equal binades require aligning the significands. -/
def Magnitude.less (x y : Magnitude) : Bool :=
  if y.coeff = 0 then false else if x.coeff = 0 then true else
  if x.leading = y.leading then decide (x.numAt y.exp < y.numAt x.exp)
  else decide (x.leading < y.leading)

def signOf (neg : Bool) : Sign := if neg then .negative else .positive

/-- Round at one quantum. The Boolean records discarded nonzero bits. -/
def roundAt (mode : RoundingMode) (neg : Bool) (x : Magnitude) (q : Int) : Magnitude × Bool :=
  let n := x.numAt q
  let d := x.denAt q
  let r := n % d
  let m := Ieee754.Rounding.roundMantissa mode (signOf neg) (n / d) (accuracyOfFraction r d)
  (⟨m, q⟩, decide (r ≠ 0))

def target (g : Grid) (x : Magnitude) : Int := g.clamp (x.leading - ((g.prec : Int) - 1))

def largest (F : Interchange) : Magnitude :=
  ⟨2 ^ F.fmt.prec - 1, (F.fmt.emax : Int) - ((F.fmt.prec : Int) - 1)⟩

/-- Recompute the quantum after a possible carry. The input is already rounded. -/
def finiteFields (F : Interchange) (neg : Bool) (r : Magnitude) : Fields :=
  if r.coeff = 0 then ⟨neg, 0, 0⟩ else
    let q := target F.fmt.grid r
    let m := r.numAt q / r.denAt q
    if m < 2 ^ F.t then ⟨neg, 0, m⟩
    else ⟨neg, (q - F.fmt.qmin + 1).toNat, m - 2 ^ F.t⟩

def overflowFields (F : Interchange) (mode : RoundingMode) (neg : Bool) : Fields :=
  if Ieee754.Rounding.overflowToInfinity mode (signOf neg) then ⟨neg, F.expMax, 0⟩
  else finiteFields F neg (largest F)

/-- The precision-only rounding is needed for tininess when the exponent was clamped.
Always round the original magnitude, never the output of gradual rounding. -/
def tinyAfter (F : Interchange) (mode : RoundingMode) (neg : Bool)
    (x rounded : Magnitude) : Bool :=
  let q := target F.fmt.gridUnbounded x
  let ru := if rounded.exp = q then rounded else (roundAt mode neg x q).1
  ru.less ⟨1, F.fmt.emin⟩

/-- Integer-only numeric delivery, including a possibly negative rounded zero. -/
def numeric (F : Interchange) (mode : RoundingMode) (neg : Bool) (x : Magnitude) :
    Result (Binary F) :=
  if x.coeff = 0 then
    ⟨Binary.ofFields F ⟨neg, 0, 0⟩, {}⟩
  else
    let p := roundAt mode neg x (target F.fmt.grid x)
    let over := (largest F).less p.1
    let fields := if over then overflowFields F mode neg else finiteFields F neg p.1
    ⟨Binary.ofFields F fields,
      { overflow := over, inexact := over || p.2,
        underflow := p.2 && tinyAfter F mode neg x p.1 }⟩

def baseExp (F : Interchange) : Kind → Int
  | .sum => F.fmt.qmin
  | .dot => 2 * F.fmt.qmin

variable {F : Interchange} {k : Kind}

/-- Specials use the existing summary policy with a dummy zero.
Only exact cancellation or zero inputs consult the summary for the numeric sign. -/
def finish (a : State F k) (mode : RoundingMode) : Result (Binary F) :=
  let s := a.summary
  if s.invalid || s.nan || s.posInf || s.negInf then
    Binary.deliver F mode (s.outcome mode 0)
  else
    let neg := if a.total = 0 then s.zeroSign mode else decide (a.total < 0)
    numeric F mode neg ⟨a.total.natAbs, baseExp F k⟩

def sumWith (mode : RoundingMode) (xs : List (Binary F)) : Result (Binary F) :=
  finish (sumState xs) mode

def dotWith (mode : RoundingMode) (xs : List (Binary F × Binary F)) : Result (Binary F) :=
  finish (dotState xs) mode

end Silmaril.Numeric.Superaccumulator.Rounding
