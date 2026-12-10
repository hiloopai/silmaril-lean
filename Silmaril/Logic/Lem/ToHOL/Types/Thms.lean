module

public import Silmaril.Logic.Lem.ToHOL.Types.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Types

/-! # Equivalences between Lem values and the standard HOL carriers -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {n : Nat} {xs : List (Ty n)} {a b : Ty n}

theorem wellFormed (h : Covers xs a) : (ty xs a).WellFormed (ops xs) :=
  Proofs.wellFormed h

theorem scoped_zero (xs : List (Ty n)) (a : Ty n) : (ty xs a).Scoped 0 := by
  induction a <;> simp [ty, HOLLight.Ty.Scoped, *]

theorem ground (xs : List (Ty n)) (a : Ty n) :
    (ty xs a).instantiate [] = ty xs a := by
  induction a <;> simp [ty, HOLLight.Ty.instantiate, *]

/-- Distinct covered types stay distinct even if their carriers coincide. -/
theorem ty_inj (ha : Covers xs a) (hb : Covers xs b) (e : ty xs a = ty xs b) : a = b :=
  Proofs.ty_inj ha hb e

variable (tm : TypeModel)

theorem carrier (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : Covers xs a) :
    ((ty xs a).denote (typeModel tm xs δ) ρ).val = Rep tm δ a :=
  Proofs.carrier tm δ ρ h

/-- The inverse is defined on every value of the standard carrier. -/
def encode (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : Covers xs a) :
    Val δ a ≃ ((ty xs a).denote (typeModel tm xs δ) ρ).val :=
  (repr tm δ a).trans (Equiv.cast (carrier tm δ ρ h).symm)

theorem encode_heq (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : Covers xs a)
    (x : Val δ a) : HEq (encode tm δ ρ h x) (repr tm δ a x) :=
  cast_heq _ _

theorem repr_apply (δ : TyEnv n) (f : Val δ (.arr a b)) (x : Val δ a) :
    repr tm δ (.arr a b) f (repr tm δ a x) = repr tm δ b (f x) :=
  congrArg (fun y => repr tm δ b (f y)) ((repr tm δ a).symm_apply_apply x)

theorem encode_apply (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})
    (h : Covers xs (.arr a b)) (f : Val δ (.arr a b)) (x : Val δ a) :
    encode tm δ ρ h f (encode tm δ ρ (covers_arr.mp h).1 x) =
      encode tm δ ρ (covers_arr.mp h).2 (f x) :=
  eq_of_heq ((HOLLight.TypeSubstitution.heq_apply (carrier tm δ ρ (covers_arr.mp h).1)
    (carrier tm δ ρ (covers_arr.mp h).2)
    (encode_heq tm δ ρ h f) (encode_heq tm δ ρ (covers_arr.mp h).1 x)).trans
    ((heq_of_eq (repr_apply tm δ f x)).trans (encode_heq tm δ ρ (covers_arr.mp h).2 (f x)).symm))

end Silmaril.Logic.Lem.ToHOL
