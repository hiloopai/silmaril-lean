module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ConcreteTracker1280

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open TypedOr Replay.Scoped Parent1281.Native Parent1281.Native.Concrete Parent1281.Native.Concrete.Parent2
open Replay (pnviDenote)
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (Carriers)
open Bounds.Realization.Lower (ambient)

def coherent {r : Result} {q : Parent1281.Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (other : Carriers String) (base : Assignment r.packet other) :
    Coherent (reduct a.bindings (model other base)) where
  pointer := Concrete.pointer other
  address := Concrete.address other
  allocated z addr := by
    change Concrete.pointer other (operation base a.bindings.declarations.allocated (operands z addr)) = _
    have args1 : operands (C := (carriers other).value) z addr 1 = addr := by
      change Fin.cases z (fun _ => addr) (Fin.succ (0 : Fin 1)) = addr
      erw [Fin.cases_succ]
    have args0 : operands (C := (carriers other).value) z addr 0 = z := rfl
    simp [operation, l.allocatedHead, allocated, Concrete.pointer, args0, args1]

theorem tracker_value {r : Result} {q : Parent1281.Linked r} (a : Tracked.Attachment q)
    (other : Carriers String) (base : Assignment r.packet other) :
    Tracked.active a (model other base) = base a.tracker (fun i => Fin.elim0 i) := by
  simp [Tracked.active, model, operation]

theorem tracker_holds {r : Result} {q : Parent1281.Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (M : UModel (ambient r.packet)) (residual : SE → Bool)
    (h : Tracked.Holds a M residual) (m : Replay.Model) :
    Replay.Holds r.terms (trackerAssignment a M m) 7506 := by
  refine ⟨_,l.term,?_⟩
  have active := (Tracked.conditions a M residual h).2.2.1
  change (trackerAssignment a M m).atom Tracked.trackerTerm
  simpa only [trackerAssignment, eq_self, ite_true] using active

theorem both {dag asserted table : ByteArray} {r : Result}
    (h : validate dag asserted table = some r) {q : Parent1281.Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (other : Carriers String) (base : Assignment r.packet other)
    (residual : SE → Bool) (query : Tracked.Holds a (model other base) residual) (m : Replay.Model) :
    let M := model other base
    let d := coherent l other base
    let shared := trackerAssignment a M (restrict d m)
    Replay.Holds r.terms shared 7506 ∧ pnviDenote shared q.aliased ≠ .null := by
  dsimp only
  refine ⟨tracker_holds l _ residual query _, ?_⟩
  have hp := Tracked.parent_from_query h a _ residual query (coherent l other base) m
  rw [a.bindings.aliased]
  exact hp

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ConcreteTracker1280
