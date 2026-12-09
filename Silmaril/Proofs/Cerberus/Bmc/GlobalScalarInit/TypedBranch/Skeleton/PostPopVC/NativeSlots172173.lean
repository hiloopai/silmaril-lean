module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Thms
import Std.Data.String.ToInt
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NativeSlots172173

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped
open Parent1281.Native
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay
  (pnviDenote pnviAllocatedTerm pnviAddrDenote pnviSort pnviKey pnviAllocated pnviAddrSort pnviAddrKey)
open Bounds.Realization.Lower (ambient)
open Silmaril.Logic.Smt.Uflia

private theorem eval_const (R : UModel signature) {s : SortCode String} (d : Decl 0 Fin.elim0 s) :
    R.eval (.app (.uf d) (fun i => Fin.elim0 i)) = R.operation d (fun i => Fin.elim0 i) := by
  change R.operation d _ = _
  congr 1
  funext i
  exact Fin.elim0 i

private theorem holds172 (R : UModel signature) :
    R.Holds binding172 ↔ pointerValue R = allocatedValue R := by
  classical
  change decide (_ = _) = true ↔ _
  rw [decide_eq_true_eq]
  have h : R.eval alloc = allocatedValue R := by
    change R.operation .allocated _ = _
    unfold allocatedValue
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · unfold operands
      erw [Fin.cases_succ, Fin.cases_succ]
      exact eval_const R .address
  have ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, ite_eq_right ne]
  change R.eval ptr = R.eval alloc ↔ _
  rw [h, show R.eval ptr = pointerValue R from eval_const R .pointer]

private theorem holds173 (R : UModel signature) :
    R.Holds binding173 ↔ aliasValue R = pointerValue R := by
  classical
  change decide (R.eval (if (0 : Fin 2) = 0 then aliased else ptr) =
    R.eval (if (1 : Fin 2) = 0 then aliased else ptr)) = true ↔ _
  have ne : (1 : Fin 2) ≠ 0 := by decide
  rw [decide_eq_true_eq, ite_eq_left rfl, ite_eq_right ne]
  rw [show R.eval aliased = aliasValue R from eval_const R .aliased,
    show R.eval ptr = pointerValue R from eval_const R .pointer]

theorem ambient172 {r : Result} {q : Parent1281.Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) :
    M.Holds (elaborated172 c) ↔ pointerValue (reduct c M) = allocatedValue (reduct c M) := by
  unfold elaborated172 Model.Holds
  rw [Model.eval_map]
  exact holds172 (reduct c M)

theorem ambient173 {r : Result} {q : Parent1281.Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) :
    M.Holds (elaborated173 c) ↔ aliasValue (reduct c M) = pointerValue (reduct c M) := by
  unfold elaborated173 Model.Holds
  rw [Model.eval_map]
  exact holds173 (reduct c M)

private theorem literal_one : "1".toInt? = some 1 := by
  apply String.toInt?_eq_some_of_toNat?_eq_some
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp))]
  decide +kernel

theorem assignment {r : Result} {q : Parent1281.Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) (d : Coherent (reduct c M)) (m : Replay.Model) :
    pnviDenote (restrict d m) q.pointer = d.pointer (pointerValue (reduct c M)) ∧
    pnviDenote (restrict d m) q.aliased = d.pointer (aliasValue (reduct c M)) ∧
    pnviDenote (restrict d m) q.allocated = d.pointer (allocatedValue (reduct c M)) := by
  rw [c.pointer, c.aliased, c.allocated]
  refine ⟨rfl,rfl,?_⟩
  simp [allocatedValue, d.allocated, pnviDenote, pnviAllocatedTerm, pnviAddrDenote, restrict,
    Replay.intDenote, provenanceTerm, intSort, pnviSort, pnviKey, pnviAllocated,
    pnviAddrSort, pnviAddrKey, addressTerm, addressKey, constantKey, literal_one]

theorem projected_nonnull {dag asserted table : ByteArray} {r : Result}
    (h : validate dag asserted table = some r) {q : Parent1281.Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) (d : Coherent (reduct c M)) (m : Replay.Model)
    (b : M.Holds (elaborated172 c)) (a : M.Holds (elaborated173 c)) :
    d.pointer (aliasValue (reduct c M)) ≠ .null := by
  obtain ⟨p,x,k⟩ := assignment c M d m
  rw [← x]
  apply Parent1281.typed_sound h q (restrict d m)
  · rw [p,k]; exact congrArg d.pointer ((ambient172 c M).mp b)
  · rw [x,p]; exact congrArg d.pointer ((ambient173 c M).mp a)

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NativeSlots172173
