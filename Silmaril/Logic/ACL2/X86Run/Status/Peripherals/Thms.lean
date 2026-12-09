module

public import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Check
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.Peripherals

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Peripherals

open Standard

theorem buffers_agree : buffers = translatedBuffers :=
  congrArg₂ PeripheralClock.TTY.mk (funext PeripheralTTY.read_equation)
    (funext fun byte => funext (PeripheralTTY.write_equation byte))

/-- The complete pinned body with both TTY calls interpreted by their pinned bodies. -/
theorem execute_equation (state : Object) :
    execute state = PeripheralClock.evalPeripherals translatedBuffers state := by
  rw [← buffers_agree]
  rfl

/-- After the clock binder, both phases use the state returned by the preceding phase. -/
theorem continuation_equation (state : Object) :
    input (output state) = evalContinuation state :=
  Proofs.Logic.ACL2.X86Run.Status.Peripherals.continuation_equation state

/-- The isolated continuation uses the same operations as the complete body. -/
theorem continuation_bindings_agree :
    continuationOperations.map (fun entry => AppView.operationIn
      (PeripheralWrite.peripheralOperations (PeripheralClock.clockTTY buffers)) entry.1) =
      continuationOperations.map (fun entry => some entry.2) := rfl

theorem execute_of_appView (state : Object) (view : appView state ≠ Object.nil) :
    execute state = state :=
  PeripheralClock.peripherals_early_return buffers state view

end Silmaril.Logic.ACL2.X86Run.Status.Peripherals
