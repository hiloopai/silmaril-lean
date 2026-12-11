module

public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Instance

/-! # Solving the grouped call constraint before factory selection -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core Inference
variable {n : Nat} {s : Core.Scheme}

/-- Every compatible specialization has the same arguments when
the most general unifier leaves no variables in those positions. -/
theorem Fits.determined {m} {f : Ty m} {ds : List (Ty n)} {h τ b μ}
    (ok : Fits f ds h τ b) (found : Inference.solve (equation f ds h) = some μ)
    (ground : ∀ i : Fin m, (μ i.val).vars = []) :
    τ = fun i => Inference.Pattern.decode Ty.param (fun _ => .bool) (μ i.val) :=
  Proofs.determined ok found ground

/-- The type of each original operand is rigid. Reserve a variable
for the residual type when no source result key was supplied. -/
def specialize (f : Scheme s) (σ : Fin s.arity → Ty n)
    (ds : List (Ty n)) (b : Ty n) (expected : Option (TupleShape.Key b)) :
    Option (Specialization f σ ds b expected) :=
  let hint := expected.map Subtype.val
  match h : solve (equation f.val ds hint) with
  | none => none
  | some μ =>
    if ground : ∀ i : Fin s.arity, (μ i.val).vars = [] then
      let decode := fun j => Pattern.decode Ty.param (fun _ => .bool) (μ j)
      let τ := fun i : Fin s.arity => decode i.val
      let out := hint.getD (decode s.arity)
      if ok : (∀ i, TupleShape.Valid (τ i) ∧ TupleShape.lower (τ i) = σ i) ∧
          (TupleShape.Valid out ∧ TupleShape.lower out = b) ∧ Fits f.val ds hint τ out then
        some ⟨fun i => ⟨τ i, ok.1 i⟩, ⟨out, ok.2.1⟩, ok.2.2, fun _ _ fit => fit.determined h ground⟩
      else none
    else none

end Silmaril.Logic.Lem.Elaboration.Shape
