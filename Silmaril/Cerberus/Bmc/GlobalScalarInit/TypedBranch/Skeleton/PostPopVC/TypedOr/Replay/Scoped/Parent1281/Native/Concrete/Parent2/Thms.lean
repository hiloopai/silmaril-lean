module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ConcreteTracker1280

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (Carriers)
open Bounds.Realization.Lower (ambient)
open Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

/-- The concrete carrier and constructor choices discharge allocated
coherence, rather than taking coherence as a premise about the query. -/
def coherent {r : Result} {q : Linked r} {a : Tracked.Attachment q} (l : LinkedTracker a)
    (other : Carriers String) (base : Assignment r.packet other) :
    Coherent (reduct a.bindings (model other base)) :=
  ConcreteTracker1280.coherent l other base

/-- Fixing allocated semantics does not alter the ambient tracker assignment. -/
theorem tracker_value {r : Result} {q : Linked r} (a : Tracked.Attachment q)
    (other : Carriers String) (base : Assignment r.packet other) :
    Tracked.active a (model other base) = base a.tracker (fun i => Fin.elim0 i) :=
  ConcreteTracker1280.tracker_value a other base

/-- Interpret exactly the checked tracker leaf using effective activation in
the attached query. No interpretation of the other inputs of parent 2 follows. -/
theorem tracker_holds {r : Result} {q : Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (M : UModel (ambient r.packet)) (residual : SE → Bool)
    (h : Tracked.Holds a M residual) (m : Replay.Model) :
    Replay.Holds r.terms (trackerAssignment a M m) 7506 :=
  ConcreteTracker1280.tracker_holds l M residual h m

/-- Node 1280 and the conclusion of parent 1281 under **one** replay assignment.
The native query-to-model transfer and the rest of parent 2 are not premises
discharged by this bounded theorem. -/
theorem both {dag asserted table : ByteArray} {r : Result}
    (h : validate dag asserted table = some r) {q : Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (other : Carriers String) (base : Assignment r.packet other)
    (residual : SE → Bool) (query : Tracked.Holds a (model other base) residual) (m : Replay.Model) :
    let M := model other base
    let d := coherent l other base
    let shared := trackerAssignment a M (restrict d m)
    Replay.Holds r.terms shared 7506 ∧ pnviDenote shared q.aliased ≠ .null :=
  ConcreteTracker1280.both h l other base residual query m

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2
