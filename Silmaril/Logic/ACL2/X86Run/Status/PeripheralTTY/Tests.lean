module

import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY

example : Source.fixObservations.all (fun (value, expected) =>
    decide (bufferFix value = expected)) = true := by decide
example : Source.readObservations.all (fun (state, expected) =>
    decide (read state = expected)) = true := by decide
example : Source.writeObservations.all (fun (byte, state, expected) =>
    decide (write byte state = expected)) = true := by decide

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``read_equation, ``write_equation, ``input_equation, ``inputA_equation,
    ``output_equation, ``outputA_equation, ``setInput_equation, ``setInputA_equation,
    ``setOutput_equation, ``setOutputA_equation, ``inputFix_equation, ``outputFix_equation,
    ``bufferFix_equation, ``Silmaril.Logic.ACL2.X86Run.Status.AppView.ttyBufferP_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 logical TTY: audited {declarations.size} declarations"
