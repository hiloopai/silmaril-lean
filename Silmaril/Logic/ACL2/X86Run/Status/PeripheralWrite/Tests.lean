module

import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms
import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Thms
import Lean

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests

open Standard

example : Source.writeObservations.all (fun (addr, value, state, dword, qword) =>
    decide (write32 addr value state = dword ∧ write64 addr value state = qword)) = true := by decide +kernel

example : Source.byteObservations.all (fun (index, value, state, updated) =>
    decide (byte index value state = updated)) = true := by decide +kernel

example : Source.phaseObservations.all (fun (state, before, after, outcome) =>
    decide (appView state = before ∧ appView (Timestamp.advance state) = after ∧
      phase state = outcome)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``RecordUpdate.readOther, ``write32, ``write64, ``byte, ``phase, ``evalPeripherals,
    ``byte_equation, ``byteA_equation, ``fixCase_equation, ``ifix_equation, ``select_equation,
    ``write32_equation, ``write64_equation, ``write64_of_app_view, ``phase_equation, ``phase_of_system_view,
    ``appView_writeTimestamp, ``appView_advance, ``appView_byte, ``appView_write32, ``appView_write64,
    ``peripherals_lowers, ``peripherals_early_return]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 logical peripheral physical write: audited {declarations.size} declarations"

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests
