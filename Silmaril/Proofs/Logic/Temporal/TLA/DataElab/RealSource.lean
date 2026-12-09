module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Proofs

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

theorem operatorAt_of_integer {id : BindingId} {op : NumericPrimitive}
    (found : IntegerSource.operatorAt id = some op) : operatorAt id = some (lift op) := by
  match id, found with
  | .declared ⟨moduleId, [.member index]⟩, found =>
    by_cases h : moduleId = realsId
    · subst h
      have none : IntegerSource.members.lookup realsId = none := by decide
      simp [IntegerSource.operatorAt, none] at found
    · simp only [operatorAt, h, ↓reduceIte, found]
      rfl

theorem external_lift_apply (policy : Policy.{u}) {id : BindingId} {op : NumericPrimitive}
    {arity : Nat} (found : IntegerSource.operatorAt id = some op)
    (admitted : signature id = some arity) (args : List Value.{u}) :
    (external policy id arity admitted).apply args =
      (interpretOperator policy op.arity (some (lift op)) (by cases op <;> rfl)).apply args := by
  revert admitted
  unfold external signature
  rw [operatorAt_of_integer found]
  intro admitted
  have : op.arity = arity := by
    have := Option.some.inj admitted
    cases op <;> simpa [lift, Operator.arity, RealPrimitive.arity, NumericPrimitive.arity] using this
  subst this
  rfl

theorem external_conservative (policy : Policy.{u}) {id : BindingId} {arity : Nat}
    (admitted : signature id = some arity)
    (admitted' : IntegerSource.signature id = some arity) (args : List Value.{u})
    (integral : ∀ x ∈ args, ∀ a, x.asReal = some a → x.asInt.isSome)
    (finite : Value.infinity ∉ args)
    (nonneg : IntegerSource.operatorAt id = some .pow →
      ∀ x (b : ℤ) a, args = [x, Value.integer b] → b < 0 → x.asReal = some a → a = 0) :
    (external policy id arity admitted).apply args =
      (IntegerSource.external policy id arity admitted').apply args := by
  obtain ⟨op, found⟩ : ∃ op, IntegerSource.operatorAt id = some op := by
    unfold IntegerSource.signature DataElab.Tagged.numericSignature at admitted'
    cases h : IntegerSource.operatorAt id with
    | none => simp [h] at admitted'
    | some op => exact ⟨op, rfl⟩
  have harity : op.arity = arity := by
    simpa [IntegerSource.signature, DataElab.Tagged.numericSignature, found] using admitted'
  subst harity
  rw [external_lift_apply policy found,
    show (IntegerSource.external policy id op.arity admitted').apply args =
      (policy.primitive op).apply args from policy.external_apply _ found admitted' args]
  have pair : ∀ x y, x ∈ args → y ∈ args →
      ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome :=
    fun x y hx hy a b ha hb => ⟨integral x hx a ha, integral y hy b hb⟩
  have nx : ∀ z ∈ args, z ≠ Value.infinity := fun z hz e => finite (e ▸ hz)
  cases op <;> try rfl
  all_goals rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> try rfl
  all_goals first
    | exact Value.realNeg_eq_intNeg policy.numeric (integral x (by simp))
    | exact Value.realPow_eq_pow policy.numeric (integral x (by simp))
        fun a b ha hy hb => nonneg found x b a (by rw [hy]) hb ha
    | have h := pair x y (by simp) (by simp)
      have h' := pair y x (by simp) (by simp)
      have hx : x = Value.infinity → y.asReal = none := fun e => absurd e (nx x (by simp))
      have hy : y = Value.infinity → x.asReal = none := fun e => absurd e (nx y (by simp))
      first
        | exact Value.realAdd_eq_add policy.numeric h
        | exact Value.realSub_eq_sub policy.numeric h
        | exact Value.realMul_eq_mul policy.numeric h
        | exact Value.extendedLe_eq_le policy.numeric h hx hy
        | exact Value.extendedLe_eq_le policy.numeric h' hy hx
        | exact Value.extendedLt_eq_lt policy.numeric h hx hy
        | exact Value.extendedLt_eq_lt policy.numeric h' hy hx
        | exact Value.realInterval_eq_interval policy.numeric h

end Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Proofs
