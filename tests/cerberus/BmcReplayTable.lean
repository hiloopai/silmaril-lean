module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay

private def obj (s x : String) : Node := ⟨.atom s, .atom x, [], 1, .atom x⟩
private def eq (l r : Nat) (x y : String) : Node :=
  ⟨boolSort, eqKey intSort, [l,r], 3, eqTerm intSort (.atom x) (.atom y)⟩
private def ab : Node := eq 0 1 "a" "b"
private def cb : Node := eq 2 1 "c" "b"
private def conj : Node := ⟨boolSort, .atom "and", [3,4], 7, andTerm [ab.expanded,cb.expanded]⟩
private def base : Array Node := #[obj "int" "a", obj "int" "b", obj "int" "c", ab, cb, conj]
private def full := base ++ #[eq 1 2 "b" "c", eq 0 2 "a" "c"]
private def p : LinkedPacket := ⟨⟨[], [], .atom "t"⟩, base, [5,3], 0⟩
private def a : Asserted.Projection := ⟨40, [⟨10,5,.slot 0⟩, ⟨20,3,.slot 1⟩]⟩
private def rows : List Replay.Row :=
  [⟨10,5,.asserted⟩, ⟨20,3,.asserted⟩, ⟨11,4,.andElim 10 1⟩, ⟨12,6,.symm 11⟩, ⟨13,7,.transTwo 20 12⟩]

#guard (run p a full [] rows).isSome
-- A different already checked, equally well-typed and asserted equality.
#guard !(run p a full [] (rows.set 3 ⟨12,6,.symm 20⟩)).isSome
#guard !(run p a full [] (rows.set 2 ⟨10,4,.andElim 10 1⟩)).isSome
#guard !(run p a full [] ((rows.set 2 ⟨12,6,.symm 11⟩).set 3 ⟨11,4,.andElim 10 1⟩)).isSome
#guard !(run p a full [] (rows.set 4 ⟨13,7,.transTwo 12 20⟩)).isSome
#guard !(extend base base (.list [.atom "eq", .atom "6", .atom "0", .atom "3"])).isSome

private def nonconstant : Replay.Model :=
  { carrier := fun _ => Unit, denote := fun _ _ => (), atom := fun _ => True,
    loaded := fun _ => .specified 0, integer := fun t => if t = .atom "a" then 0 else 1,
    getUnspecifiedInt := fun _ => 0 }
-- Setting every atom true cannot make an equality of unequal denotations true.
example : ¬ eval nonconstant (eqTerm intSort (.atom "a") (.atom "b")) := by
  change (0 : Int) ≠ 1
  decide +kernel
