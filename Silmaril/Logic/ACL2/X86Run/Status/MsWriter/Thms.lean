module

public import Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Check
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.MsWriter

open Standard

/-- The first arm of the native dispatch tests :MS and returns its value formal. -/
theorem fixCase_equation (value : Object) :
    value = AppView.eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) := rfl

theorem selectedFix_equation (value : Object) :
    InhibitWriter.selectedFix ms.field value =
      AppView.eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) :=
  fixCase_equation value

/-- The shared table needs the selected fix only at MS for this writer. -/
theorem writeA_equation_of_fix (fix : Object → Object → Object) (value state : Object)
    (h : fix ms.field value = value) :
    write value state = eval fix Source.writeAFormals Source.writeA (by rfl) ![value, state] := by
  change write value state = InhibitWriter.setWith fix ms.key value state
  unfold InhibitWriter.setWith
  rw [show ms.key.car = ms.field from rfl, h]
  rfl

theorem writeA_equation (value state : Object) :
    write value state = eval InhibitWriter.selectedFix Source.writeAFormals Source.writeA
      (by rfl) ![value, state] :=
  writeA_equation_of_fix InhibitWriter.selectedFix value state
    ((selectedFix_equation value).trans (fixCase_equation value).symm)

theorem write_equation (value state : Object) :
    write value state = eval InhibitWriter.selectedFix Source.writeFormals Source.write
      (by decide) ![value, state] := rfl

theorem write_nil_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    write .nil state = state := by
  have repair : toRecord AppView.primitives state = .cons .nil state := by simp [toRecord, h]
  change InhibitWriter.setRecord AppView.primitives ms.key .nil .nil state = state
  unfold InhibitWriter.setRecord
  rw [repair]
  rfl

end Silmaril.Logic.ACL2.X86Run.Status.MsWriter
