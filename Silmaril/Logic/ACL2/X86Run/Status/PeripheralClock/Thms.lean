module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Check
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms
import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralClock

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock

open Standard Object

theorem readCount_equation (state : Object) :
    readCount state = eval Source.readCountFormals Source.readCount (by decide) (fun _ => state) := rfl

theorem readCountA_equation (state : Object) :
    readCount state = eval Source.readCountAFormals Source.readCountA (by decide) (fun _ => state) := rfl

theorem writeCount_equation (value state : Object) :
    writeCount value state = eval Source.writeCountFormals Source.writeCount (by decide) ![value, state] := rfl

theorem writeCountA_equation (value state : Object) :
    writeCount value state = eval Source.writeCountAFormals Source.writeCountA (by decide) ![value, state] := rfl

theorem countFix_equation (value : Object) :
    selectedFix countKey value = eval Source.countFixFormals Source.countFix (by decide) (fun _ => value) := rfl

theorem readFlags_equation (state : Object) :
    readFlags state = eval Source.readFlagsFormals Source.readFlags (by decide) (fun _ => state) := rfl

theorem readFlagsA_equation (state : Object) :
    readFlags state = eval Source.readFlagsAFormals Source.readFlagsA (by decide) (fun _ => state) := rfl

theorem readByte_equation (index state : Object) :
    readByte index state = eval Source.readByteFormals Source.readByte (by decide) ![index, state] := rfl

theorem readByteA_equation (index state : Object) :
    readByte index state = eval Source.readByteAFormals Source.readByteA (by decide) ![index, state] := rfl

theorem writeFault_equation (value state : Object) :
    writeFault value state = eval Source.writeFaultFormals Source.writeFault (by decide) ![value, state] := rfl

theorem writeFaultA_equation (value state : Object) :
    writeFault value state = eval Source.writeFaultAFormals Source.writeFaultA (by decide) ![value, state] := rfl

theorem faultFix_equation (value : Object) :
    selectedFix fault.field value = eval Source.faultFixFormals Source.faultFix (by decide) (fun _ => value) := rfl

theorem interruptFlag_equation (value : Object) :
    interruptFlag value = eval Source.interruptFlagFormals Source.interruptFlag (by decide) (fun _ => value) := rfl

theorem fixFlags_equation (value : Object) :
    fixFlags value = eval Source.fixFlagsFormals Source.fixFlags (by decide) (fun _ => value) := rfl

theorem fault_after_reset (state : Object) :
    readFault (writeCount (integer 0) state) = readFault state :=
  RecordUpdate.readOther fieldRules Tlb.recordFields (.cons countKey nil) (integer 0)
    fault.key fault.fallback state (by decide) (.inl rfl)

section
attribute [local irreducible] readCount writeCount readFlags readByte interruptFlag readFault writeFault
attribute [local irreducible] Object.binaryAdd Object.less

set_option maxHeartbeats 500000 in
theorem advance_equation (state : Object) :
    advance state = eval Source.stateFormals Source.transition (by decide) (fun _ => state) := rfl

end

theorem phase_equation (state : Object) :
    phase state = eval Source.stateFormals Source.phase (by decide) (fun _ => state) :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralClock.phase_equation state

theorem advance_of_no_signal (state : Object) (h : signal (readCount state) state = nil) :
    advance state = writeCount ((integer 1).binaryAdd (readCount state)) state := by
  simp [advance, h]

theorem advance_of_signal (state : Object) (h : signal (readCount state) state ≠ nil) :
    advance state = writeFault (.cons interrupt nil) (writeCount (integer 0) state) :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralClock.advance_of_signal fault_after_reset state h

theorem peripherals_early_return (tty : TTY) (state : Object) (h : appView state ≠ nil) :
    evalPeripherals tty state = state :=
  PeripheralWrite.peripherals_early_return (clockTTY tty) state h

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock
