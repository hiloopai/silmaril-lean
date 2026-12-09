module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Infinity.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals.Infinity

/-! # Laws of the designated `Infinity` and the extended order

`Value.infinity` is outside `Real` and differs from every integer, real,
boolean, set, character, function, tuple, record and string. On two reals the
extended order is the field order. Against a real, `Infinity` is above
(`r \leq Infinity`, `r < Infinity`) and not below (`Infinity \leq r` and
`Infinity < r` are `FALSE`). `Infinity \leq Infinity` is the reflexive arm
and `Infinity < Infinity` is `FALSE`. On every other operand pair the
extended order is `realLe`, so finite comparisons, integer coherence and the
fixed policy are unchanged there. No arithmetic on `Infinity` is stated. -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Value

/-! ### Distinguishability -/

theorem real_ne_infinity (r : ℝ) : real.{u} r ≠ infinity := InfinityProofs.real_ne_infinity r

theorem integer_ne_infinity (n : ℤ) : integer.{u} n ≠ infinity :=
  fun h => Kind.noConfusion (tagged_inj.mp h).1

theorem boolean_ne_infinity (b : Bool) : boolean.{u} b ≠ infinity :=
  fun h => Kind.noConfusion (tagged_inj.mp h).1

theorem set_ne_infinity (s : SetData.{u}) : set s ≠ infinity :=
  fun h => Kind.noConfusion (tagged_inj.mp h).1

theorem function_ne_infinity (g : Graph.{u}) : function g ≠ infinity :=
  fun h => Kind.noConfusion (tagged_inj.mp h).1

theorem character_ne_infinity (c : Char) : character.{u} c ≠ infinity :=
  fun h => Kind.noConfusion (tagged_inj.mp h).1

/-- No string, in particular not `"Infinity"`, is the designated value. -/
theorem string_ne_infinity (s : String) : string.{u} s ≠ infinity := function_ne_infinity _

@[simp] theorem asReal_infinity : (infinity.{u}).asReal = none := InfinityProofs.asReal_infinity

@[simp] theorem asInt_infinity : (infinity.{u}).asInt = none :=
  decode_eq_none fun ⟨n, h⟩ => integer_ne_infinity n h

/-- `Infinity \notin Real`, the condition of the reference `CHOOSE`. -/
theorem infinity_not_mem_reals : ¬ SetData.reals.mem infinity.{u} :=
  fun h => let ⟨r, hr⟩ := SetData.mem_reals.mp h; real_ne_infinity r hr

theorem infinity_not_mem_integers : ¬ SetData.integers.mem infinity.{u} :=
  fun h => let ⟨n, hn⟩ := SetData.mem_integers.mp h; integer_ne_infinity n hn

variable (policy : Unspecified.{u})

/-! ### The stipulated order -/

@[simp] theorem extendedLe_real (a b : ℝ) :
    extendedLe policy (real a) (real b) = ofProp (a ≤ b) := InfinityProofs.extendedLe_real policy a b

@[simp] theorem extendedLt_real (a b : ℝ) :
    extendedLt policy (real a) (real b) = ofProp (a < b) := InfinityProofs.extendedLt_real policy a b

/-- The arm `(a \in Real) /\ (b = Infinity) → TRUE`. -/
@[simp] theorem extendedLe_real_infinity (a : ℝ) :
    extendedLe policy (real a) infinity = boolean true :=
  InfinityProofs.extendedLe_real_infinity policy a

/-- The arm `(a = Infinity) /\ (b \in Real) → FALSE`. -/
@[simp] theorem extendedLe_infinity_real (a : ℝ) :
    extendedLe policy infinity (real a) = boolean false :=
  InfinityProofs.extendedLe_infinity_real policy a

@[simp] theorem extendedLt_real_infinity (a : ℝ) :
    extendedLt policy (real a) infinity = boolean true :=
  InfinityProofs.extendedLt_real_infinity policy a

@[simp] theorem extendedLt_infinity_real (a : ℝ) :
    extendedLt policy infinity (real a) = boolean false :=
  InfinityProofs.extendedLt_infinity_real policy a

/-- The arm `a = b → TRUE`, for every value, `Infinity` included. -/
@[simp] theorem extendedLe_self (x : Value.{u}) : extendedLe policy x x = boolean true :=
  InfinityProofs.extendedLe_self policy x

/-- `a < a` is `FALSE` for every value, by `a # a` being `FALSE`. -/
@[simp] theorem extendedLt_self (x : Value.{u}) : extendedLt policy x x = boolean false :=
  InfinityProofs.extendedLt_self policy x

/-- Off the `Infinity`-against-real pairs the extended order is `realLe`. -/
theorem extendedLe_eq_realLe {x y : Value.{u}} (hx : x = infinity → y.asReal = none)
    (hy : y = infinity → x.asReal = none) : extendedLe policy x y = realLe policy x y :=
  InfinityProofs.extendedLe_eq_realLe policy hx hy

theorem extendedLt_eq_realLt {x y : Value.{u}} (hx : x = infinity → y.asReal = none)
    (hy : y = infinity → x.asReal = none) : extendedLt policy x y = realLt policy x y :=
  InfinityProofs.extendedLt_eq_realLt policy hx hy

/-- Unequal operands with a non-real member, other than `Infinity` against a
real, keep the fixed `.le` policy on the original operands. This includes
`Infinity` against any other non-real value: the arms that would decide it
name `MinusInfinity`, which is not designated. -/
theorem extendedLe_bad {x y : Value.{u}} (hxy : x.asReal = none ∨ y.asReal = none) (hne : x ≠ y)
    (hx : x = infinity → y.asReal = none) (hy : y = infinity → x.asReal = none) :
    extendedLe policy x y = policy .le [x, y] :=
  InfinityProofs.extendedLe_bad policy hxy hne hx hy

/-! ### Integer coherence -/

/-- The extended order equals the integer `\leq`, policy calls included,
unless both operands are reals with a non-integral one, or one operand is
`Infinity` and the other a real. -/
theorem extendedLe_eq_le {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome)
    (hx : x = infinity → y.asReal = none) (hy : y = infinity → x.asReal = none) :
    extendedLe policy x y = le policy x y := by
  rw [extendedLe_eq_realLe policy hx hy, realLe_eq_le policy h]

theorem extendedLt_eq_lt {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome)
    (hx : x = infinity → y.asReal = none) (hy : y = infinity → x.asReal = none) :
    extendedLt policy x y = lt policy x y := by
  rw [extendedLt_eq_realLt policy hx hy, realLt_eq_lt policy h]

@[simp] theorem extendedLe_integer (a b : ℤ) :
    extendedLe policy (integer a) (integer b) = ofProp (a ≤ b) := by
  rw [← real_intCast, ← real_intCast, extendedLe_real, Int.cast_le]

@[simp] theorem extendedLt_integer (a b : ℤ) :
    extendedLt policy (integer a) (integer b) = ofProp (a < b) := by
  rw [← real_intCast, ← real_intCast, extendedLt_real, Int.cast_lt]

/-- The integer `\leq` has no `Infinity` arm: it calls the policy. -/
theorem le_integer_infinity (n : ℤ) :
    le policy (integer n) infinity = policy .le [integer n, infinity] := by
  simp [le, integer_ne_infinity]

end Value

namespace ProtoReals

open Value

variable (policy : Unspecified.{u})

/-- The designated value meets both `CHOOSE` conditions for every candidate
`MinusInfinity` outside `Real ∪ {Infinity}`. -/
theorem infinities_infinity {minf : Value.{u}} (hm : minf.asReal = none) (hne : minf ≠ infinity) :
    Infinities infinity minf := ⟨asReal_infinity, hm, hne⟩

/-- The pinned `Reals.tla` condition holds under the extended order. -/
theorem pinnedInfinity_infinity : PinnedInfinity (extendedLt policy) infinity.{u} :=
  ⟨infinity_not_mem_reals, extendedLt_real_infinity policy⟩

/-- `extendedLe` satisfies every Fig. 18.5b arm for a candidate
`MinusInfinity` when the fixed policy gives the two `MinusInfinity`
arms their stipulated values. The profile itself fixes neither. -/
theorem leArms_extendedLe {minf : Value.{u}} (hm : Infinities infinity minf)
    (below : policy .le [infinity, minf] = boolean false)
    (above : policy .le [minf, infinity] = boolean true) :
    LeArms (extendedLe policy) infinity minf :=
  InfinityProofs.leArms_extendedLe policy hm below above

/-- The arms determine the order on `Real ∪ {Infinity}`: every operator
satisfying them, for any `MinusInfinity`, agrees there with `extendedLe`. -/
theorem LeArms.eq_extendedLe {le : Value.{u} → Value.{u} → Value.{u}} {minf : Value.{u}}
    (arms : LeArms le infinity minf) {x y : Value.{u}}
    (hx : x.asReal.isSome ∨ x = infinity) (hy : y.asReal.isSome ∨ y = infinity) :
    le x y = extendedLe policy x y :=
  InfinityProofs.LeArms.eq_extendedLe policy arms hx hy

end ProtoReals

end Silmaril.Logic.Temporal.TLA.Data.Tagged
