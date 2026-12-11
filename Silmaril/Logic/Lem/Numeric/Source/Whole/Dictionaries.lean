module

public import Silmaril.Logic.Lem.Numeric.Shallow.Qualified
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # Dictionary abstraction determines a complete numeric family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Signature
open Core (TypeModel TyEnv Val)
variable (q : Signature) (T : TypeModel)

def erasedEquiv {n} (δ : TyEnv n) {a b : Core.Ty n} (h : a = b) :
    @Val n T δ a ≃ @Val n T δ b where
  toFun x := h ▸ x
  invFun x := h.symm ▸ x
  left_inv _ := by cases h; rfl
  right_inv _ := by cases h; rfl

/-- Full dictionary functions index a unique primitive assignment.
This uses all declared arguments, including unused dictionaries. -/
def dictionaryEquiv : q.lower.scheme.Values T ≃ q.Values T :=
  letI := T
  Equiv.piCongrRight fun ν => Equiv.piCongrRight fun _ => Equiv.piCongrRight fun δ =>
    let a := q.plain.scheme.body
    let args := fun i => (q.needs.get i).goal.dict
    let before := Equiv.cast (congrArg HOL.Pointed.carrier (q.lower.scheme.body.denote_erase ν δ).symm)
    let arrow := erasedEquiv T δ (erase_arrows q.needs a ν)
    let after := Equiv.cast (congrArg HOL.Pointed.carrier (a.denote_erase ν δ))
    (before.trans arrow).trans ((Datatype.uncurried δ args (a.erase ν)).trans (Equiv.piCongrRight fun _ => after))

theorem dictionaryEquiv_apply (v : q.lower.scheme.Values T) : q.dictionaryEquiv T v = q.uncurry v := rfl

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Signature
