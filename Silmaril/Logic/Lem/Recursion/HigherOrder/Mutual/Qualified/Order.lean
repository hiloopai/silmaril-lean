module

public import Silmaril.Logic.Lem.CrossTarget.Order.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # A permutation of a qualified scheme is invertible on entire model families -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Order.Alignment
open Core Classes

variable {T : TypeModel} {q p : Qualified} (a : Alignment q p)

abbrev Family (q : Qualified) := (δ : TyEnv q.plain.arity) → Val δ q.lower.body

/-- Pull back the family along a type-parameter permutation. Cast the
*value type* in the inverse so closed specializations can reduce in
the kernel without comparing two functions on parameter indices. -/
def assignments : @Family T q ≃ ((δ : TyEnv p.plain.arity) → @Val _ T (δ ∘ a.params) q.lower.body) :=
  let e := Equiv.arrowCongr a.params (Equiv.refl HOL.Pointed)
  let V := fun δ => Val δ q.lower.body
  let g := Equiv.piCongrLeft' V e
  let back := fun (f : (δ : TyEnv p.plain.arity) → V (e.symm δ)) η =>
    cast (congrArg V (e.symm_apply_apply η)) (f (e η))
  have h : back = g.invFun := funext fun _ => funext fun _ =>
    eq_of_heq ((cast_heq _ _).trans (eqRec_heq _ _).symm)
  ⟨g.toFun, back, h.symm ▸ g.left_inv, h.symm ▸ g.right_inv⟩

/-- Change assignment, specialize the arrow, permute the inputs, then
curry again. Inverting this equivalence builds the public interpretation
from the one solved at a shared recursive assignment. -/
def families : @Family T q ≃ @Family T p :=
  let σ := Ty.param ∘ a.params
  a.assignments.trans <|
    Equiv.piCongrRight fun δ =>
      let spec := Equiv.cast (congrArg HOL.Pointed.carrier (q.lower.body.denote_subst σ δ).symm)
      let arr := Equiv.cast (congrArg (Val δ) (q.subst_lower σ))
      let args := a.arguments Ty.param (Val δ)
      let result := Equiv.cast (congrArg (Val δ) a.body)
      (((spec.trans arr).trans (Datatype.uncurried δ (q.domains σ) (q.plain.body.subst σ))).trans
        (Equiv.arrowCongr args.symm result)).trans (Datatype.uncurried δ (p.domains Ty.param) p.plain.body).symm

end Silmaril.Logic.Lem.CrossTarget.Order.Alignment
