module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Check
import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralWrite
import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite

open Standard Object

theorem byte_equation (index value state : Object) :
    byte index value state = eval Source.byteFormals Source.byte (by decide) ![index, value, state] := rfl

theorem byteA_equation (index value state : Object) :
    byte index value state = eval Source.byteAFormals Source.byteA
      (by decide) ![index, value, state] := rfl

theorem fixCase_equation (value : Object) :
    fixByte value = eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) := rfl

theorem ifix_equation (value : Object) :
    value.ifix = eval Source.ifixFormals Source.ifix (by decide) (fun _ => value) :=
  X86Run.WithStep.PackedSetters.ifix_equation value

theorem select_equation (value width low : Object) :
    value.partSelectWidthLow width low =
      eval Source.selectFormals Source.select (by decide) ![value, width, low] := rfl

section

attribute [local irreducible] byte appView Object.partSelectWidthLow Object.ifix Object.binaryAdd

set_option maxHeartbeats 500000 in
theorem write32_equation (address value state : Object) :
    write32 address value state = eval Source.write32Formals Source.write32
      (by decide) ![address, value, state] := rfl

attribute [local irreducible] write32

set_option maxHeartbeats 500000 in
theorem write64_equation (address value state : Object) :
    write64 address value state = eval Source.write64Formals Source.write64
      (by decide) ![address, value, state] := rfl

end

theorem appView_writeTimestamp (value state : Object) :
    appView (Timestamp.write value state) = appView state :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralWrite.appView_writeTimestamp value state

theorem appView_byte (index value state : Object) : appView (byte index value state) = appView state :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralWrite.appView_byte index value state

theorem appView_write32 (address value state : Object) :
    appView (write32 address value state) = appView state := by
  unfold write32
  split <;> simp only [appView_byte]

theorem appView_write64 (address value state : Object) :
    appView (write64 address value state) = appView state := by
  unfold write64
  split <;> simp only [appView_write32]

theorem appView_advance (state : Object) : appView (Timestamp.advance state) = appView state :=
  appView_writeTimestamp _ state

theorem phase_equation (state : Object) :
    phase state = eval Source.peripheralsFormals Source.physicalPhase (by decide) (fun _ => state) := rfl

theorem phase_of_system_view (state : Object) (h : appView state = nil) :
    phase state = write64 (integer 256) (Timestamp.narrow ((integer 1).binaryAdd (Timestamp.read state)))
      (Timestamp.advance state) := by
  simp [phase, h, appView_advance]

theorem write64_of_app_view (addr val state : Object) (h : appView state ≠ nil) :
    write64 addr val state = state := by simp [write64, logicalNot, h]

/-- The actual peripheral body returns before either update or any clock/TTY call. -/
theorem peripherals_early_return (rest : ClockTTY) (state : Object) (h : appView state ≠ nil) :
    evalPeripherals rest state = state := by
  change (if appView state = nil then _ else state) = state
  simp [h]

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite
