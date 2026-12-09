module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.RealSource

/-! Laws of the exact-decimal source profile. -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.RealSource

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

variable (policy : Policy.{u})

theorem external_integer_apply {id : BindingId} {op : NumericPrimitive} {arity : Nat}
    (found : operatorAt id = some (.inl op)) (admitted : signature id = some arity)
    (args : List Value.{u}) :
    (external policy id arity admitted).apply args = (policy.primitive op).apply args := by
  revert admitted
  unfold external signature
  rw [found]
  exact fun admitted => by cases Option.some.inj admitted; rfl

theorem external_real_apply {id : BindingId} {op : RealPrimitive} {arity : Nat}
    (found : operatorAt id = some (.inr op)) (admitted : signature id = some arity)
    (args : List Value.{u}) :
    (external policy id arity admitted).apply args = (op.interpret policy).apply args := by
  revert admitted
  unfold external signature
  rw [found]
  exact fun admitted => by cases Option.some.inj admitted; rfl

@[simp] theorem div_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .div).apply [x, y] = Value.div policy.numeric x y := rfl

@[simp] theorem reals_apply :
    (RealPrimitive.interpret policy .reals).apply [] = Value.set SetData.reals := rfl

theorem operatorAt_div : operatorAt divId = some (.inr .div) := by decide

@[simp] theorem infinity_apply :
    (RealPrimitive.interpret policy .infinity).apply [] = Value.infinity := rfl

/-- `Infinity` is admitted at the pinned Reals member 2 only. -/
theorem operatorAt_infinity : operatorAt infinityId = some (.inr .infinity) := by decide

@[simp] theorem add_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .add).apply [x, y] = Value.realAdd policy.numeric x y := rfl

@[simp] theorem sub_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .sub).apply [x, y] = Value.realSub policy.numeric x y := rfl

@[simp] theorem mul_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .mul).apply [x, y] = Value.realMul policy.numeric x y := rfl

@[simp] theorem neg_apply (x : Value.{u}) :
    (RealPrimitive.interpret policy .neg).apply [x] = Value.realNeg policy.numeric x := rfl

@[simp] theorem le_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .le).apply [x, y] = Value.extendedLe policy.numeric x y := rfl

@[simp] theorem ge_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .ge).apply [x, y] = Value.extendedLe policy.numeric y x := rfl

@[simp] theorem lt_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .lt).apply [x, y] = Value.extendedLt policy.numeric x y := rfl

@[simp] theorem gt_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .gt).apply [x, y] = Value.extendedLt policy.numeric y x := rfl

@[simp] theorem pow_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .pow).apply [x, y] = Value.realPow policy.numeric x y := rfl

@[simp] theorem interval_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .interval).apply [x, y] =
      Value.realInterval policy.numeric x y := rfl

/-- Outside the pinned Reals module, the table is the integer profile's table
with the ordered-field operators routed to their real interpretations. -/
theorem operatorAt_of_integer {id : BindingId} {op : NumericPrimitive}
    (found : IntegerSource.operatorAt id = some op) : operatorAt id = some (lift op) :=
  Proofs.operatorAt_of_integer found

/-- Integer conservativity of the whole profile. At every attested Naturals or
Integers identity, including `^`, the real profile returns the integer
profile's value on arguments that are each a tagged integer or not a real,
other than `Infinity`, except that at `^` a nonzero base with a negative
exponent is now interpreted (`external_pow_nonzero`). This includes `..` on
integer bounds. In particular a non-real operand reaches the same fixed policy
call. `Infinity` is excluded because the order operators interpret it against
a real (`external_le_infinity`). -/
theorem external_conservative {id : BindingId} {arity : Nat}
    (admitted : signature id = some arity)
    (admitted' : IntegerSource.signature id = some arity) (args : List Value.{u})
    (integral : ∀ x ∈ args, ∀ a, x.asReal = some a → x.asInt.isSome)
    (finite : Value.infinity ∉ args)
    (nonneg : IntegerSource.operatorAt id = some .pow →
      ∀ x (b : ℤ) a, args = [x, Value.integer b] → b < 0 → x.asReal = some a → a = 0) :
    (external policy id arity admitted).apply args =
      (IntegerSource.external policy id arity admitted').apply args :=
  Proofs.external_conservative policy admitted admitted' args integral finite nonneg

/-- At the attested `\leq` identity, a real is below `Infinity` and
`Infinity` is not below a real (Fig. 18.5b). -/
theorem external_le_infinity {id : BindingId} (found : IntegerSource.operatorAt id = some .le)
    (admitted : signature id = some 2) (a : ℝ) :
    (external policy id 2 admitted).apply [Value.real a, Value.infinity] = Value.boolean true ∧
      (external policy id 2 admitted).apply [Value.infinity, Value.real a] =
        Value.boolean false := by
  have found' : operatorAt id = some (.inr .le) := by rw [operatorAt_of_integer found]; rfl
  rw [external_real_apply policy found', external_real_apply policy found', le_apply, le_apply,
    Value.extendedLe_real_infinity, Value.extendedLe_infinity_real]
  exact ⟨rfl, rfl⟩

/-- The integer-only profile is unchanged: its `\leq` calls the fixed policy
on an integer and `Infinity`, where the real profile returns `TRUE`. -/
theorem integer_external_le_infinity {id : BindingId} (found : IntegerSource.operatorAt id = some .le)
    (admitted : IntegerSource.signature id = some 2) (n : ℤ) :
    (IntegerSource.external policy id 2 admitted).apply [Value.integer n, Value.infinity] =
      policy.numeric .le [Value.integer n, Value.infinity] := by
  refine (policy.external_apply _ found admitted [Value.integer n, Value.infinity]).trans ?_
  rw [Policy.le_apply]
  exact Value.le_integer_infinity _ n

/-- At the attested `^` identity, a nonzero real base takes every integer
exponent to the real `a ^ b`. At a negative exponent this is the one slice
where the profiles differ: the unchanged integer profile keeps its fixed
policy call there (`integer_external_pow_neg`). -/
theorem external_pow_nonzero {id : BindingId} (found : IntegerSource.operatorAt id = some .pow)
    (admitted : signature id = some 2) {a : ℝ} (ha : a ≠ 0) (b : ℤ) :
    (external policy id 2 admitted).apply [Value.real a, Value.integer b] = Value.real (a ^ b) := by
  rw [external_real_apply policy (by rw [operatorAt_of_integer found]; rfl), pow_apply,
    Value.realPow_real_intCast _ a b (.inl ha)]

/-- The integer-only profile is unchanged: its `^` calls the fixed policy at
every negative exponent, whatever the base. -/
theorem integer_external_pow_neg {id : BindingId} (found : IntegerSource.operatorAt id = some .pow)
    (admitted : IntegerSource.signature id = some 2) (x : Value.{u}) {b : ℤ} (hb : b < 0) :
    (IntegerSource.external policy id 2 admitted).apply [x, Value.integer b] =
      policy.numeric .pow [x, Value.integer b] := by
  refine (policy.external_apply _ found admitted [x, Value.integer b]).trans ?_
  rw [Policy.pow_apply]
  cases hx : x.asInt <;> simp [Value.pow, hx, not_le.mpr hb]

/-- At the attested `..` identity, two real bounds give the integers between
them, `{n ∈ Int : a ≤ n ∧ n ≤ b}` (Fig. 18.6). -/
theorem external_interval_real {id : BindingId}
    (found : IntegerSource.operatorAt id = some .interval)
    (admitted : signature id = some 2) (a b : ℝ) :
    (external policy id 2 admitted).apply [Value.real a, Value.real b] =
      Value.set (SetData.realRange a b) := by
  rw [external_real_apply policy (by rw [operatorAt_of_integer found]; rfl), interval_apply,
    Value.realInterval_real]

/-- The integer-only profile is unchanged: its `..` calls the fixed policy at a
non-integral left bound, where the real profile gives a set of integers. -/
theorem integer_external_interval_not_integral {id : BindingId}
    (found : IntegerSource.operatorAt id = some .interval)
    (admitted : IntegerSource.signature id = some 2) {r : ℝ} (hr : ∀ n : ℤ, (n : ℝ) ≠ r)
    (y : Value.{u}) :
    (IntegerSource.external policy id 2 admitted).apply [Value.real r, y] =
      policy.numeric .interval [Value.real r, y] := by
  refine (policy.external_apply _ found admitted [Value.real r, y]).trans ?_
  rw [Policy.interval_apply]
  simp [Value.interval, Value.asInt_real_of_not_integral hr]

theorem decimalTerm?_isSome {whole : Nat} {digits : List Char} :
    (decimalTerm? whole digits).isSome ↔ Data.Tagged.Decimal.valid digits := by
  unfold decimalTerm?
  split <;> simp_all

/-- Exact decimal denotation: an admitted literal evaluates to the real
`c₁⋯cₘd₁⋯dₙ / 10ⁿ` under every tagged policy and valuation. -/
theorem eval_decimalTerm {whole : Nat} {digits : List Char} {term : Term signature}
    (h : decimalTerm? whole digits = some term) (valuation : Valuation Value.{u})
    (witnesses : Nat → Value.{u}) :
    term.eval policy.operations policy.booleans (external policy) valuation witnesses =
      Value.decimal whole digits := by
  unfold decimalTerm? at h
  split at h
  · cases h
    simp only [Term.eval, Term.evalList, Policy.numeral_eq]
    rw [external_real_apply policy operatorAt_div, div_apply,
      Value.decimal_eq_div policy.numeric]
    rfl
  · cases h

end Silmaril.Logic.Temporal.TLA.DataElab.RealSource
