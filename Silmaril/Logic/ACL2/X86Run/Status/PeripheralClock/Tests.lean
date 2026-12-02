module

import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Lean

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Tests

open Standard

example : Source.phaseObservations.all (fun (state, clockResult, phaseResult) =>
    decide (advance state = clockResult ∧ phase state = phaseResult)) = true := by decide +kernel

example : Source.flagObservations.all (fun (value, result) =>
    decide (interruptFlag value = result)) = true := by decide +kernel

example : Source.writeObservations.all (fun (value, state, countResult, faultResult) =>
    decide (writeCount value state = countResult ∧ writeFault value state = faultResult)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``readCount_equation, ``readCountA_equation, ``writeCount_equation, ``writeCountA_equation,
    ``countFix_equation, ``readFlags_equation, ``readFlagsA_equation, ``readByte_equation, ``readByteA_equation,
    ``writeFault_equation, ``writeFaultA_equation, ``faultFix_equation, ``interruptFlag_equation, ``fixFlags_equation,
    ``fault_after_reset, ``advance_equation, ``phase_equation, ``advance_of_no_signal, ``advance_of_signal,
    ``evalPeripherals, ``peripherals_early_return]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 logical peripheral clock: audited {declarations.size} declarations"

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Tests
