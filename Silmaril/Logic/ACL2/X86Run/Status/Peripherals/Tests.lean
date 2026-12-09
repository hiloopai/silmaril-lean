module

import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Observations
import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms
import Silmaril.Logic.ACL2.Standard.Pure.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.Status.Peripherals
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.Standard

example : observations.all (fun (state, result) => decide (execute state = result)) = true := by
  decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``execute_equation, ``buffers_agree, ``continuation_equation, ``continuation_bindings_agree,
    ``execute_of_appView,
    ``PeripheralClock.phase_equation,
    ``PeripheralClock.advance_equation, ``PeripheralClock.fault_after_reset,
    ``PeripheralWrite.phase_equation, ``PeripheralWrite.write64_equation,
    ``PeripheralWrite.write32_equation, ``PeripheralWrite.byteA_equation,
    ``PeripheralTTY.read_equation, ``PeripheralTTY.write_equation, ``PeripheralTTY.bufferFix_equation,
    ``Pure.mvNth_native, ``PeripheralClock.peripherals_early_return]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 complete logical peripheral equation: audited {declarations.size} declarations"
