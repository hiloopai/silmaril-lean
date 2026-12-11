module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Primitives
import Silmaril.Logic.Lem.Numeric.Vector.Church.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
open Core (TypeModel TyEnv)

theorem observe_body (T U : TypeModel) {s : Core.Scheme} (c : Sym s) (δ : TyEnv s.arity) :
    letI := U
    observe T U c δ ((body c).value (noGlobals U) δ) = model T s c δ := by
  let _ := U
  cases c with
  | bitLit b => rfl
  | empty => exact decode_encode (T := U) (a := elem) δ Fin.elim0
  | cons w =>
      funext x xs
      exact decode_encode (T := U) (a := elem) δ (Fin.cases x xs)
  | get w i =>
      funext xs
      exact eval_get (T := U) (Γ := Fin.elim0) (a := elem) δ (fun i => i.elim0) xs i
  | sub w start count fits =>
      funext xs
      let f := Pattern.sliceIndex start count fits
      have gatherEq := Church.eval_gather (T := U) (Γ := Fin.elim0) (a := elem) δ (fun i => i.elim0) xs f
      exact (congrArg (decode (T := U) elem count δ) gatherEq).trans
        (decode_encode (T := U) (a := elem) δ (xs ∘ f))

end Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
