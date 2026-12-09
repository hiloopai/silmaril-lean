module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Check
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
    let resume : Pml4EntryFields.Call 4 := fun args =>
      let address := args 1
      let entry := args 2
      let marking := args 3
      let result := Pml4EntryFields.eval calls.permission calls.pdpt
        Pml4EntryFields.Source.permissionFormals Pml4EntryFields.Source.permission (by rfl)
        ![args 0, entry, state, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7]
      let next : Pml4EntryFields.Call 14 := fun nextArgs =>
        Pml4Returns.eval (returnCalls calls) Pml4Returns.Source.finishFormals Pml4Returns.Source.finish
          (by rfl) ![address, marking, calls.pdpt nextArgs]
      let fault := Pml4Returns.eval (returnCalls calls) Pml4Returns.Source.faultFormals Pml4Returns.Source.fault
        (by rfl) ![entry, address, marking, result]
      Pml4EntryFields.eval calls.permission next Pml4EntryFields.Source.nextCallFormals
        Pml4EntryFields.Source.nextCall (by rfl)
        ![args 0, entry, result, fault, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7]
    walk calls linear base state ctrl =
      eval (preludeOperations calls resume) Source.preludeFormals Source.prelude
        (by rfl) ![linear, base, state] := by
  simp only [walk, continuation, ← prelude_equation, ← Pml4EntryFields.permission_equation,
    ← Pml4EntryFields.advance_equation, ← Pml4Returns.faultReturn_equation, ← Pml4Returns.finish_equation]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
