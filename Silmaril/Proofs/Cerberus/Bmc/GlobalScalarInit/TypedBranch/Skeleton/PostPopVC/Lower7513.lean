module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower.Defs

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513

open Silmaril.Logic.Smt.Uflia
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization
open Lower

theorem eval_reduct {p : Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.LinkedPacket}
    (c : Checked p) (M : Model (ambient p)) :
    M.eval (elaborated c) = (M.reduct c.declarations.map).eval formula :=
  Model.eval_map c.declarations.map M formula

theorem holds_order {p : Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.LinkedPacket}
    (c : Checked p) (M : Model (ambient p)) : M.Holds (elaborated c) ↔ order c M := by
  rw [Model.Holds, eval_reduct]
  simp [formula, order, Model.eval, Model.algebra, Model.apply, Model.reduct,
    Silmaril.Logic.Algebraic.ManySorted.Model.eval, Heads.map]
  apply Iff.of_eq
  congr 1
  all_goals
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    funext k
    exact Fin.elim0 k

theorem pnvi_term : Term.map toPnvi formula = bound .lower 0 := by
  unfold formula bound le Term.map
  change (.app (Operation.le (A := Signature)) _ : Formula Signature) = .app .le _
  congr 1
  funext j
  by_cases h : j = 0 <;> simp [h, Silmaril.Logic.Algebraic.ManySorted.Term.map,
    Signature.expandMap, Operation.map, toPnvi, app1, pointer]
  all_goals
    funext i
    congr 1
    funext j
    congr 1
    funext k
    exact Fin.elim0 k

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513
