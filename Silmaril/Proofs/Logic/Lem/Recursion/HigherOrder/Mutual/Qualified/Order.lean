module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Order

namespace Silmaril.Logic.Lem.CrossTarget.Order.Alignment.Proofs
open Core Classes

variable {T : TypeModel} {q p : Qualified} (a : Alignment q p) {F : Fragment} (M : Model F)

private theorem cast_val {n} (δ : TyEnv n) {u v : Ty n} (h : u = v) (x : Val δ u) :
    Equiv.cast (congrArg (Val δ) h) x = h ▸ x := by cases h; rfl

public theorem wrapper_family (c : F.Const q.lower) :
    (a.wrapper c).value M = a.families (M _ c) := by
  funext δ
  apply (Datatype.uncurried δ (p.domains Ty.param) p.plain.body).injective
  funext ds
  change Curried.uncurry _ _ _ _ ds = Curried.uncurry _ _ _ (Curried.curry _ _ _ _) ds
  erw [a.eval_wrapper, Curried.uncurry_curry]
  let σ := Ty.param ∘ a.params
  change _ = Equiv.cast (congrArg (Val δ) a.body)
    (Curried.uncurry δ (q.domains σ) _ (Equiv.cast (congrArg (Val δ) (q.subst_lower σ))
      ((Ref.mk _ c σ).eval M δ)) (a.arguments Ty.param (Val δ) ds))
  erw [cast_val, cast_val]
  rfl

end Silmaril.Logic.Lem.CrossTarget.Order.Alignment.Proofs
