module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralClock

open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock
open Silmaril.Logic.ACL2.Standard Object

section
attribute [local irreducible] readCount writeCount readFlags readByte interruptFlag readFault writeFault
attribute [local irreducible] appView PeripheralWrite.write64 Timestamp.write Timestamp.narrow Timestamp.read
attribute [local irreducible] Object.binaryAdd Object.less

set_option maxHeartbeats 500000 in
theorem phase_equation (state : Object) :
    phase state = eval Source.stateFormals Source.phase (by decide) (fun _ => state) := by
  change phase state = if appView state = nil then
    advance (if appView (Timestamp.advance state) = nil then
      PeripheralWrite.write64 (integer 256) (Timestamp.narrow ((integer 1).binaryAdd (Timestamp.read state)))
        (Timestamp.advance state)
    else Timestamp.advance state)
  else state
  by_cases view : appView state = nil <;> simp [phase, PeripheralWrite.phase, view]


end

theorem advance_of_signal
    (fault_after_reset : ∀ state, readFault (writeCount (integer 0) state) = readFault state)
    (state : Object) (h : signal (readCount state) state ≠ nil) :
    advance state = writeFault (.cons interrupt nil) (writeCount (integer 0) state) := by
  have noFault : readFault state = nil := by
    by_contra pending
    simp [signal, logicalNot, pending] at h
  simp [advance, h, fault_after_reset, noFault]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralClock
