module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2

open Bounds.Realization.Lower (ambient)
open Silmaril.Logic.Smt.Uflia (Carriers)

/-- The actual tracker leaf used by native parent 2. It carries only the
activation source, not the installed implication or the sources of 1281. -/
structure LinkedTracker {r : Result} {q : Linked r} (a : Tracked.Attachment q) : Type where
  row : r.table.lookup 1280 = some ⟨7506,[],[.tracker]⟩
  term : Replay.meaning r.terms 7506 = some Tracked.trackerTerm
  allocatedHead : a.bindings.declarations.allocated.val = pnviAllocated

def check {r : Result} {q : Linked r} (a : Tracked.Attachment q) : Option (LinkedTracker a) :=
  if h : r.table.lookup 1280 = some ⟨7506,[],[.tracker]⟩ ∧
      Replay.meaning r.terms 7506 = some Tracked.trackerTerm ∧
      a.bindings.declarations.allocated.val = pnviAllocated then
    some ⟨h.1,h.2.1,h.2.2⟩
  else none

/-- Interpret the checked tracker from the same ambient head. Other replay
atoms retain their supplied assignment; no new truth assumption is added. -/
def trackerAssignment {r : Result} {q : Linked r} (a : Tracked.Attachment q)
    (M : UModel (ambient r.packet)) (m : Replay.Model) : Replay.Model :=
  { m with atom := fun t => if t = Tracked.trackerTerm then Tracked.active a M = true else m.atom t }

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2
