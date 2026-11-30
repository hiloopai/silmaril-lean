module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders

open Standard

/-- The public wrapper evaluates the selected logical implementation on any object. -/
theorem enablePeripherals_equation (state : Object) :
    enablePeripherals state = AppView.eval Source.enablePeripheralsFormals Source.enablePeripherals
      (by decide) (fun _ => state) := rfl

theorem enablePeripheralsA_equation (state : Object) :
    enablePeripherals state = AppView.eval Source.enablePeripheralsAFormals Source.enablePeripheralsA
      (by decide) (fun _ => state) := rfl

theorem handleExceptions_equation (state : Object) :
    handleExceptions state = AppView.eval Source.handleExceptionsFormals Source.handleExceptions
      (by decide) (fun _ => state) := rfl

theorem handleExceptionsA_equation (state : Object) :
    handleExceptions state = AppView.eval Source.handleExceptionsAFormals Source.handleExceptionsA
      (by decide) (fun _ => state) := rfl

/-- Rejected record encodings read as the declared default for both scalar keys. -/
theorem defaults_of_not_recordP (state : Object) (h : recordP AppView.primitives state = false) :
    enablePeripherals state = .truth ∧ handleExceptions state = .truth :=
  ⟨AppView.persistentRead_of_not_recordP _ _ state h, AppView.persistentRead_of_not_recordP _ _ state h⟩

/-- Both selected writer fix branches call the same total Boolean fix. -/
theorem fixCase_equation (value : Object) :
    AppView.eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) =
      Object.ofBool (decide (value ≠ .nil)) := rfl

theorem inhibitInterrupts_equation (state : Object) :
    inhibitInterrupts state = AppView.eval Source.inhibitInterruptsFormals Source.inhibitInterrupts
      (by decide) (fun _ => state) := rfl

theorem inhibitInterruptsA_equation (state : Object) :
    inhibitInterrupts state = AppView.eval Source.inhibitInterruptsAFormals Source.inhibitInterruptsA
      (by decide) (fun _ => state) := rfl

/-- Rejected record encodings read NIL at the interrupt-inhibition field. -/
theorem inhibitInterrupts_of_not_recordP (state : Object)
    (h : recordP AppView.primitives state = false) : inhibitInterrupts state = .nil :=
  AppView.persistentRead_of_not_recordP inhibitInterruptsKey .nil state h

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders
