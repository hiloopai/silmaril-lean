module

import Silmaril.Logic.Lem.TupleShape.Thms

/-! # Grouping after specialization of a parameter and a sized nominal -/

namespace Silmaril.Logic.Lem.TupleShape
open Core

private def triple : Ty 0 := tuple [.nat, .bool, .nat]
private def nested : Ty 0 := .prod .nat (.prod .bool .nat)

example : triple ≠ nested := by intro h; cases h
example : lower triple = nested := by rw [triple, lower_tuple]; rfl
example : lower nested = nested := rfl
example : clear nested = false := rfl

private def binary : Ty 1 := .prod .nat (.param 0)
private def pair : Ty 0 := .prod .bool .nat

example : ((ofClear binary rfl).subst (fun _ => ofClear pair rfl)).val = nested := rfl

-- Even a forged import identical to the private tag cannot be used as a carrier.
example : ¬Nonempty (Key triple) := by rw [key_iff]; decide +kernel

example (path) (n width sizes) (ws : Fin sizes → Nat) (ts : Fin width → Ty n) :
    ¬Nonempty (Key (.named ⟨path, "#tuple", width, sizes⟩ ws ts)) := by
  rw [key_iff]; simp [Ordinary, allowed]

private def box : TypeCtor := ⟨["Demo"], "box", 1, 1⟩
private def sized : Numeric.Ty 1 1 :=
  .named box (fun _ => .var 0) fun _ => Symbolic.tuple [.nat, .bool, .param 0]

example (w : Nat) : lower ((sized.subst (fun _ => .nat) (fun _ => .lit w)).erase Fin.elim0) =
    (Ty.named box (fun _ => w) (fun _ => nested) : Ty 0) := by
  rw [Symbolic.lower_erase, Symbolic.lower_subst]
  simp [sized, Symbolic.lower, rebuild, tagged, tupleHead, box, Symbolic.lower_tuple, nest,
    Numeric.Ty.subst, Numeric.Ty.erase, Ty.specialize, NumExpr.subst, NumExpr.eval, nested]

end Silmaril.Logic.Lem.TupleShape
