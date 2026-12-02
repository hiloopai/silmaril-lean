module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check
public import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Thms
public import Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.InhibitWriter

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter

open Standard

theorem fix_selected (value : Object) :
    selectedFix BooleanReaders.inhibitInterruptsKey value =
      AppView.eval BooleanReaders.Source.fixFormals BooleanReaders.Source.fixCase
        (by decide) (fun _ => value) := rfl

theorem fixTop_equation (fix : Object → Object → Object) (key value : Object) :
    fix key.car value = eval fix Source.fixTopFormals Source.fixTop (by rfl) ![key, value] := rfl

theorem setRecord_equation (fix : Object → Object → Object) (key value state : Object) :
    setWith fix key value state =
      eval fix Source.setRecordFormals Source.setRecord (by rfl) ![key, value, state] :=
  Proofs.Logic.ACL2.X86Run.Status.InhibitWriter.setRecord_equation fix key value state

theorem xw_equation (fix : Object → Object → Object) (field index value state : Object) :
    setWith fix (.cons field index) value state =
      eval fix Source.xwFormals Source.xw (by rfl) ![field, index, value, state] := rfl

/-- The selected writer reaches just one field of the element-fix dispatch. -/
theorem writeA_equation_of_fix (fix : Object → Object → Object) (value state : Object)
    (h : fix BooleanReaders.inhibitInterruptsKey value = boolFix value) :
    write value state = eval fix Source.writeAFormals Source.writeA (by rfl) ![value, state] := by
  change write value state = setRecord AppView.primitives
    (.cons BooleanReaders.inhibitInterruptsKey .nil) .nil (fix BooleanReaders.inhibitInterruptsKey value) state
  rw [h]
  rfl

theorem writeA_equation (value state : Object) :
    write value state = eval selectedFix Source.writeAFormals Source.writeA (by rfl) ![value, state] :=
  writeA_equation_of_fix selectedFix value state rfl

theorem write_equation (value state : Object) :
    write value state = eval selectedFix Source.writeFormals Source.write (by decide) ![value, state] := rfl

/-- The writer and reader checks use the same interpretation of the landed setter. -/
theorem setEntries_equation (fix : Object → Object → Object) (key value entries : Object) :
    setEntries AppView.primitives key (AppView.elemDefault key.car) value entries =
      eval fix BooleanReaders.Source.setEntriesFormals BooleanReaders.Source.setEntries
        (by rfl) ![key, value, entries] :=
  RecordUpdate.setEntries_equation key value entries

theorem write_nil_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    write .nil state = state := by
  have repair : toRecord AppView.primitives state = .cons .nil state := by simp [toRecord, h]
  unfold write setRecord
  change (let record := toRecord AppView.primitives state
    let updated := setEntries AppView.primitives (.cons BooleanReaders.inhibitInterruptsKey .nil)
      .nil .nil record.car
    if updated = .nil then record.cdr else .cons updated record.cdr) = state
  rw [repair]
  rfl

end Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter
