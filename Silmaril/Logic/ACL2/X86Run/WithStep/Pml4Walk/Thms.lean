module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4Walk
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk

open Standard Object Status

theorem markingView_equation (state : Object) :
    markingView state = eval readerOperations Source.markingViewFormals Source.markingView
      (by rfl) ![state] := rfl

theorem markingViewA_equation (state : Object) :
    markingView state = eval readerOperations Source.markingViewAFormals Source.markingViewA
      (by rfl) ![state] := rfl

theorem readMarking_equation (state : Object) :
    markingView state = eval readerOperations Source.readMarkingFormals Source.readMarking
      (by rfl) ![state] := rfl

theorem markingView_of_not_recordP (state : Object) (h : recordP AppView.primitives state = false) :
    markingView state = truth := AppView.persistentRead_of_not_recordP markingViewKey nil state h

attribute [local irreducible] appView markingView PhysicalRead.read64 Rip.logext loghead
  partInstallWidthLow logicalNot

theorem prelude_equation (calls : Calls) (resume : Pml4EntryFields.Call 4) (linear base state : Object) :
    prelude calls resume linear base state =
      eval (preludeOperations calls resume) Source.preludeFormals Source.prelude
        (by rfl) ![linear, base, state] := rfl

/-- Compose the certified prelude, permission, next-call and return projections. -/
theorem walk_equation (calls : Calls) (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    walk calls linear base state ctrl = projectedWalk calls linear base state ctrl := by
  simp only [projectedWalk, walk, continuation, ← prelude_equation, ← Pml4EntryFields.permission_equation,
    ← Pml4EntryFields.advance_equation, ← Pml4Returns.faultReturn_equation, ← Pml4Returns.finish_equation]

/-- Compose the projected parent with the certified entry address and marking fields. -/
theorem logicalWalk_equation (permission : Pml4EntryFields.Call 15) (pdpt : Pml4EntryFields.Call 14)
    (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    walk (logicalCalls permission pdpt) linear base state ctrl =
      projectedWalk (sourceCalls permission pdpt) linear base state ctrl := by
  rw [walk_equation, Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4Walk.logicalCalls_eq_sourceCalls]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
