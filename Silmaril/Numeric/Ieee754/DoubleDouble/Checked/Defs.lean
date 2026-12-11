module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Defs

/-!
# Checked finite double-double arithmetic

`Checked.ofRat 1.25e-20` elaborates the literal in the rationals.
`Checked.ofScientific 125 (-22)` takes the same exact input as two integers.
Neither path first rounds decimal digits to a binary64 word. All operations
normalize their outputs and canonicalize a zero result to two positive zeros.

Flags describe the final approximation. A tiny or inexact intermediate round
alone does not set a flag. This is a reference policy for pairs, with no
floating-point environment or assumed hardware instruction sequence.

All operands may be unnormalized. An infinity or NaN in either word of
either operand rejects with `invalidOperation`, before checking the divisor.
Zero over zero also signals `invalidOperation`. Other divisions by zero
reject with `divisionByZero`. Conversion overflow rejects with `overflow`
and `inexact`. Rejection returns `none` and never synthesizes an infinity
or NaN. There is no total scientific literal instance for the pair type.

Run `lake build --wfail +Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Tests`
for the proofs and kernel examples.
-/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Checked

/-- Tininess is tested on the final sum against the least normal binary64.
Underflow requires both tininess and loss of information. -/
def finiteFlags (q v : ℚ) : Flags :=
  { inexact := decide (v ≠ q)
    underflow := decide (v ≠ q ∧ |v| < (2 : ℚ) ^ Std.BinFormat.binary64.emin) }

/-- Successful normalized approximation with a half-subnormal absolute error floor. -/
def Approximates (q : ℚ) (z : DoubleDouble) (flags : Flags) : Prop :=
  z.Normalized ∧ ∃ v, z.toRat? = some v ∧ flags = finiteFlags q v ∧
    |v - q| ≤ max ((2 : ℚ) ^ (-106 : ℤ) * |q|) ((2 : ℚ) ^ (-1075 : ℤ))

/-- Round the exact input and its residual, then normalize to settle midpoint ties.
Overflow at either high round rejects the result. -/
def ofRat (q : ℚ) : Result (Option DoubleDouble) :=
  let out := (split? q).bind normalize?
  let flags := match out.bind toRat? with
    | some v => finiteFlags q v
    | none => { overflow := true, inexact := true }
  ⟨out, flags⟩

/-- Interpret signed coefficient and exponent as an exact decimal before rounding. -/
def ofScientific (m e : Int) : Result (Option DoubleDouble) :=
  ofRat (Exact.Decimal.ofScaled m e).toRat

/-- A nonfinite operand or the indeterminate quotient zero over zero. -/
def invalid : Result (Option DoubleDouble) := ⟨none, { invalidOperation := true }⟩

/-- Negate the exact sum and normalize it. An unnormalized input can exceed the range. -/
def neg (x : DoubleDouble) : Result (Option DoubleDouble) :=
  match x.toRat? with
  | some a => ofRat (-a)
  | none => invalid

/-- Check both operands before arithmetic, including the zero-divisor test. -/
def binary (f : ℚ → ℚ → Result (Option DoubleDouble)) (x y : DoubleDouble) :
    Result (Option DoubleDouble) :=
  match x.toRat?, y.toRat? with
  | some a, some b => f a b
  | _, _ => invalid

def add (x y : DoubleDouble) : Result (Option DoubleDouble) :=
  binary (fun a b => ofRat (a + b)) x y

def sub (x y : DoubleDouble) : Result (Option DoubleDouble) :=
  binary (fun a b => ofRat (a - b)) x y

def mul (x y : DoubleDouble) : Result (Option DoubleDouble) :=
  binary (fun a b => ofRat (a * b)) x y

/-- Test the entire signed sum of the divisor, including cancellation and signed zeros. -/
def div (x y : DoubleDouble) : Result (Option DoubleDouble) :=
  binary (fun a b =>
    if b = 0 then
      if a = 0 then invalid else ⟨none, { divisionByZero := true }⟩
    else ofRat (a / b)) x y

end Silmaril.Numeric.Ieee754.DoubleDouble.Checked
