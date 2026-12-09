module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Defs

/-! # Real numbers and exact decimals

The carrier is Mathlib's complete ordered field `ℝ`, which satisfies the
`IsModelOfReals` conjuncts of *Specifying Systems* Fig. 18.5a. A real that is
an integer is the tagged integer itself, so `Int ⊆ Real` holds in the value
universe as in §18.4. Every other real has its own tag with a Dedekind-cut
payload. Decimal literals are exact rationals, cast into this field.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- The codes of the rationals below `r`. Distinct reals have distinct cuts. -/
noncomputable def realCode (r : ℝ) : ZFSet.{u} :=
  ZFSet.range fun q : ULift.{u} {q : ℚ // (q : ℝ) < r} => natCode (Encodable.encode q.down.val)

namespace Value

/-- Integral reals normalize to the integer embedding. -/
noncomputable def real (r : ℝ) : Value.{u} :=
  open Classical in
  if (⌊r⌋ : ℝ) = r then integer ⌊r⌋ else tagged .real (realCode r)

noncomputable def asReal : Value.{u} → Option ℝ := decode real

/-- Ordinary real division. The reference chooses a real `c` with `a = b * c`,
which is unique exactly when `b ≠ 0`. A zero divisor and non-real operands use
the caller's fixed policy. -/
noncomputable def div (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => if b ≠ 0 then real (a / b) else policy .div [x, y]
  | _, _ => policy .div [x, y]

/-! ## Ordered-field operations

*Specifying Systems* Fig. 18.6 defines `+`, `-`, `*`, `^` and `\leq` of
Naturals as the ProtoReals operators of Fig. 18.5, on every real. `<` is `\leq` together
with inequality, and Fig. 18.7 defines `-. a` as `0 - a`. These operations
compute in `ℝ` on any two real operands, integral or not. On any other operand
they take exactly the fixed-policy branch of the integer operations, with the
same operation tag and argument list. -/

/-- ProtoReals `a + b` on reals. -/
noncomputable def realAdd (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => real (a + b)
  | _, _ => policy .add [x, y]

/-- ProtoReals `a - b`: the real `c` with `c + b = a`. -/
noncomputable def realSub (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => real (a - b)
  | _, _ => policy .sub [x, y]

/-- ProtoReals `a * b` on reals. -/
noncomputable def realMul (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => real (a * b)
  | _, _ => policy .mul [x, y]

/-- Integers `-. a == 0 - a` on reals. A non-real operand keeps the integer
negation's policy call. -/
noncomputable def realNeg (policy : Unspecified.{u}) (x : Value.{u}) : Value.{u} :=
  match x.asReal with
  | some a => real (-a)
  | none => policy .intNeg [x]

/-- ProtoReals `a \leq b`. On non-real operands the reference CASE has the arm
`a = b → TRUE`; the remaining non-real cases use the fixed policy. The
`Infinity` arms are not interpreted. -/
noncomputable def realLe (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  open Classical in
  match x.asReal, y.asReal with
  | some a, some b => ofProp (a ≤ b)
  | _, _ => if x = y then boolean true else policy .le [x, y]

/-- Naturals `a < b == (a \leq b) /\ (a # b)`. -/
noncomputable def realLt (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  ofProp ((realLe policy x y).isTrue ∧ x ≠ y)

/-- ProtoReals `a ^ b` at a real base and an integer exponent, on the slice
`a # 0` or `b > 0`.

Fig. 18.5b's conjuncts `a^1 = a` and `a^(m+n) = a^m * a^n` (for `a # 0` and
integers `m`, `n`) fix `a ^ b` as Mathlib's integer power for every nonzero
real `a`; at a negative exponent this is the reciprocal of a natural power.
The conjunct `0^b = 0` (for `b > 0`) fixes the zero base. `0 ^ b` with
`b ≤ 0`, including `0 ^ 0`, lies outside the reference domain. Every other
operand pair takes the integer power's policy branch, with the same tag and
arguments: this includes non-integral exponents, which the reference also
describes but this operation does not interpret. -/
noncomputable def realPow (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asInt with
  | some a, some b => if a ≠ 0 ∨ 0 < b then real (a ^ b) else policy .pow [x, y]
  | _, _ => policy .pow [x, y]

end Value

noncomputable def SetData.reals : SetData.{u} :=
  ⟨ZFSet.range (fun r : ULift.{u} ℝ => (Value.real.{u} r.down).code)⟩

/-- Naturals `a .. b == {i ∈ Int : (a ≤ i) ∧ (i ≤ b)}` (Fig. 18.6) for real
bounds `a` and `b`. The members are the tagged integers between the bounds in
the field order of `ℝ`; this is a set of integers, not an interval of reals. -/
noncomputable def SetData.realRange (a b : ℝ) : SetData.{u} :=
  integers.sep (fun v => ∃ n : ℤ, Value.integer n = v ∧ a ≤ n ∧ (n : ℝ) ≤ b)

/-- Naturals `a .. b` on real bounds, integral or not. Fig. 18.6 defines it by
comprehension over `Int` with the ProtoReals `\leq`, whose first CASE arm is
the field order whenever both sides are reals. A bound that is not a real
keeps the integer interval's policy call, with the same tag and arguments. -/
noncomputable def Value.realInterval (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => set (SetData.realRange a b)
  | _, _ => policy .interval [x, y]

namespace Decimal

/-- The natural number written by a list of decimal digits, most significant first. -/
def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0

/-- §16.1.11: `c₁⋯cₘ.d₁⋯dₙ` is `c₁⋯cₘd₁⋯dₙ / 10ⁿ`. -/
def numerator (whole : Nat) (digits : List Char) : Nat :=
  whole * 10 ^ digits.length + digitsValue digits

def denominator (digits : List Char) : Nat := 10 ^ digits.length

/-- The exact rational denoted by a decimal literal with the given digits. -/
def value (whole : Nat) (digits : List Char) : ℚ :=
  (numerator whole digits : ℚ) / denominator digits

/-- The parser's fractional text must be a nonempty run of ASCII digits. -/
def valid (digits : List Char) : Bool :=
  !digits.isEmpty && digits.all Char.isDigit

end Decimal

/-- The real denoted by a decimal literal. -/
noncomputable def Value.decimal (whole : Nat) (digits : List Char) : Value.{u} :=
  real (Decimal.value whole digits)

end Silmaril.Logic.Temporal.TLA.Data.Tagged
