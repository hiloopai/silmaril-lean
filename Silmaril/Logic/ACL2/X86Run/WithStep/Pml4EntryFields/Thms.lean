module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields

open Standard Object

variable (check : Call 15) (walk : Call 14)

attribute [local irreducible] loghead partSelectWidthLow ash mvNth

theorem fixTable_equation (entry : Object) :
    fixEntry entry = eval check walk Source.fixTableFormals Source.fixTable (by rfl) ![entry] := rfl

theorem fixPml4_equation (entry : Object) :
    fixEntry entry = eval check walk Source.fixPml4Formals Source.fixPml4 (by rfl) ![entry] := rfl

theorem entryUser_equation (entry : Object) :
    field 1 2 entry = eval check walk Source.entryUserFormals Source.entryUser (by rfl) ![entry] := rfl

theorem entryWrite_equation (entry : Object) :
    field 1 1 entry = eval check walk Source.entryWriteFormals Source.entryWrite (by rfl) ![entry] := rfl

theorem entryExecuteDisable_equation (entry : Object) :
    field 1 63 entry =
      eval check walk Source.entryExecuteDisableFormals Source.entryExecuteDisable (by rfl) ![entry] := rfl

theorem entryPdpt_equation (entry : Object) :
    field 40 12 entry = eval check walk Source.entryPdptFormals Source.entryPdpt (by rfl) ![entry] := rfl

attribute [local irreducible] field

theorem pageUser_equation (entry : Object) :
    field 1 2 entry = eval check walk Source.pageUserFormals Source.pageUser (by rfl) ![entry] := rfl

theorem pageWrite_equation (entry : Object) :
    field 1 1 entry = eval check walk Source.pageWriteFormals Source.pageWrite (by rfl) ![entry] := rfl

theorem pageExecuteDisable_equation (entry : Object) :
    field 1 63 entry =
      eval check walk Source.pageExecuteDisableFormals Source.pageExecuteDisable (by rfl) ![entry] := rfl

theorem permission_equation (linear entry state : Object) (ctrl : Control) :
    permission check linear entry state ctrl =
      eval check walk Source.permissionFormals Source.permission (by rfl)
        ![linear, entry, state, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7] := rfl

/-- For a NIL source flag, the next-stage call receives MV-NTH 2 of the permission return. -/
theorem advance_equation (linear entry result fault : Object) (ctrl : Control) :
    advance walk linear entry result fault ctrl =
      eval check walk Source.nextCallFormals Source.nextCall (by rfl)
        ![linear, entry, result, fault, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7] := rfl

/-- With a NIL MV-NTH 0 of the permission result, the next call receives the entry fields. -/
theorem advance_of_nil (linear entry result fault : Object) (ctrl : Control)
    (h : (integer 0).mvNth result = nil) :
    advance walk linear entry result fault ctrl =
      walk ![linear, tableBase entry, field 1 2 entry, field 1 1 entry, field 1 63 entry,
        ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, (integer 2).mvNth result] :=
  ite_eq_left h

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields
