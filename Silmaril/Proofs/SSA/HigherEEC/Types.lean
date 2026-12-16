module

public import Silmaril.SSA.HigherEEC.Types

public section

namespace Silmaril.Proofs.SSA.HigherEEC

open CategoryTheory Silmaril.SSA.HigherEEC
open _root_.SSA (Model Distributive)
open _root_.SSA.EEC

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] (M : Model V) {B : Type} (b : B → V)

mutual
theorem valObj_ofValue : (a : VTy B) → valObj M b (ofValue a) = vty M b a
  | .base _ => rfl
  | .unit => rfl
  | .zero => rfl
  | .prod x y => congrArg₂ _ (valObj_ofValue x) (valObj_ofValue y)
  | .sum x y => congrArg₂ _ (valObj_ofValue x) (valObj_ofValue y)
  | .lolli p q => congrArg₂ M.hom (compObj_ofComputation p) (compObj_ofComputation q)

theorem compObj_ofComputation : (p : CTy B) → compObj M b (ofComputation p) = cty M b p
  | .one => rfl
  | .ans => rfl
  | .top => rfl
  | .empty => rfl
  | .tensor a q => congrArg₂ M.cop (valObj_ofValue a) (compObj_ofComputation q)
  | .arr a q => congrArg₂ M.pow (valObj_ofValue a) (compObj_ofComputation q)
  | .with_ p q => congrArg₂ M.prod (compObj_ofComputation p) (compObj_ofComputation q)
  | .oplus p q => congrArg₂ M.coprod (compObj_ofComputation p) (compObj_ofComputation q)
end

end Silmaril.Proofs.SSA.HigherEEC
