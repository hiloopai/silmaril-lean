module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BoundsRealization

open Silmaril.Logic.Smt.Uflia
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Skeleton.PostPopVC.TypedOr Skeleton.PostPopVC.TypedOr.Bounds
open Skeleton.PostPopVC.TypedOr.Bounds.Realization
open Realization.Decl
open Skeleton.PostPopVC
open GuardBinding.Semantics (Valuation)

private theorem prov_agrees (M : Model Signature) (h : Datatype M)
    (p : M.carriers.value Ptr) :
    (h.pointer p).provenance (Realization.project M h).offProvenance = unary M provDecl p := by
  cases e : h.pointer p with
  | allocated prov idx =>
    have he : h.pointer.symm (.allocated prov idx) = p := by simp [← e]
    exact (he ▸ h.prov_allocated prov idx).symm
  | null => simp [Skeleton.PostPopVC.Body1.Pointer.provenance,Realization.project,← e]
  | fn => simp [Skeleton.PostPopVC.Body1.Pointer.provenance,Realization.project,← e]

private theorem index_agrees (M : Model Signature) (h : Datatype M)
    (p : M.carriers.value Ptr) :
    (h.pointer p).address (Realization.project M h).offAddress = unary M indexDecl (unary M addressDecl p) := by
  rw [h.index_law]
  cases e : h.pointer p with
  | allocated prov idx =>
    have he : h.pointer.symm (.allocated prov idx) = p := by simp [← e]
    exact (he ▸ h.addr_allocated prov idx).symm
  | null => simp [Skeleton.PostPopVC.Body1.Pointer.address,Realization.project,← e]
  | fn => simp [Skeleton.PostPopVC.Body1.Pointer.address,Realization.project,← e]

private theorem eval_const (M : Model Signature) (n : Site) :
    M.eval (pointer n) = const M n := by
  change M.operation (pointerDecl n) _ = M.operation (pointerDecl n) _
  congr
  funext i
  exact Fin.elim0 i

private theorem eval_app1 (M : Model Signature) {a b : SortCode String}
    (d : Signature.operations 1 (fun _ => a) b) (x : Term Signature a) :
    M.eval (app1 d x) = unary M d (M.eval x) := rfl

private theorem holds_le (M : Model Signature) (a b : Term Signature .int) :
    M.Holds (le a b) ↔ M.eval a ≤ M.eval b := by
  simp [Model.Holds,le,Model.eval,Model.algebra,Silmaril.Logic.Algebraic.ManySorted.Model.eval,Model.apply]

theorem compare {p : LinkedPacket} {s : Side} {i : Nat} {q : Bounds.Linked p s i}
    (link : LinkedSite q) (M : Model Realization.Signature) (h : Datatype M) :
    M.Holds (bound s link.site) ↔ predicate (Realization.project M h) s q.name := by
  cases s <;> simp only [bound,holds_le,eval_app1,eval_const,predicate,Realization.project,link.indexed]
  all_goals
    change _ ↔ _ ≤ (h.pointer (const M link.site)).address (Realization.project M h).offAddress
    rw [index_agrees]
    rw [← prov_agrees M h (const M link.site)]
    rfl

theorem ingredients (M : Model Realization.Signature) (h : Datatype M)
    (name : String) (i : Site) (found : site? name = some i) :
    ((Realization.project M h).pointer name).isNull = unary M testerDecl (const M i) ∧
    ((Realization.project M h).pointer name).provenance (Realization.project M h).offProvenance = unary M provDecl (const M i) ∧
    ((Realization.project M h).pointer name).address (Realization.project M h).offAddress =
      unary M indexDecl (unary M addressDecl (const M i)) := by
  have hp : (Realization.project M h).pointer name = h.pointer (const M i) := by simp [Realization.project,found]
  rw [hp]
  exact ⟨(h.null_law _).symm,prov_agrees M h _,index_agrees M h _⟩

theorem checked_ref {p : LinkedPacket} {s : Side} {i : Nat} {q : Bounds.Linked p s i}
    (link : LinkedSite q) (M : Model Realization.Signature) (h : Datatype M)
    (v : Valuation) (other : Replay.Model) :
    Replay.Holds p.nodes (Bounds.realize v (Realization.project M h) other) i ↔ M.Holds (bound s link.site) :=
  (Bounds.comparison_agrees q v (Realization.project M h) other).trans (compare link M h).symm

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BoundsRealization
