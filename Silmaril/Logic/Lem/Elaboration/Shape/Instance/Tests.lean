module

import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms
meta import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms

/-! # Substitution through nominal arguments, partial calls and erased collisions -/

namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

private def carrier : Ty 0 := .prod .bool (.prod .nat .bool)
private def flat : TupleShape.Key carrier := ⟨TupleShape.tuple [.bool, .nat, .bool],
  by decide +kernel, by rw [TupleShape.lower_tuple]; rfl⟩
private def nested : TupleShape.Key carrier := ⟨carrier, rfl, rfl⟩
private def box {n} (a : Ty n) : Ty n := .named ⟨["Demo"], "box", 1, 1⟩ (fun _ => 2) fun _ => a
private def funSig : Core.Scheme := ⟨1, .arr (box (.param 0)) (.arr (.param 0) (.param 0))⟩
private def template : Scheme funSig := TupleShape.ofClear _ (by decide +kernel)
private def args : Fin 1 → Ty 0 := fun _ => carrier

private def call (a b : TupleShape.Key carrier) (h : Option (TupleShape.Key carrier)) :=
  (specialize template args [box a.val, b.val] carrier h).map (·.result.val)

#guard call flat flat none == some flat.val
#guard call nested nested (some nested) == some nested.val
#guard (call flat nested none).isNone
#guard (call flat flat (some nested)).isNone
#guard (specialize template (fun _ => .bool) [box flat.val, flat.val] carrier none).isNone
#guard (specialize template args [box flat.val] (.arr carrier carrier) none).map (·.result.val)
  == some (.arr flat.val flat.val)

private def cod : Core.Scheme := ⟨1, .param 0⟩
private def value : Scheme cod := TupleShape.ofClear _ rfl

-- A bare carrier supplies no evidence for the result-only parameter.
#guard (specialize value args [] carrier none).isNone
#guard (specialize value args [] carrier (some flat)).map (fun x => (x.args ⟨0, by decide⟩).val) == some flat.val

end Silmaril.Logic.Lem.Elaboration.Shape
