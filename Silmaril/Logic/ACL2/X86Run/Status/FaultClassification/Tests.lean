module

import Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
import Lean

open Silmaril.Logic.ACL2 Standard Object X86Run.Status.FaultClassification

example : Source.observations.all (fun (input, pageResult, interruptResult) =>
    decide (ofBool (page input) = pageResult ∧
      ofBool (interrupt input) = interruptResult)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``page_equation, ``interrupt_equation, ``trueList_equation, ``len_equation,
    ``integerRange_equation, ``unsigned8_equation, ``unsigned64_equation, ``signed48_equation,
    ``X86Run.WithStep.AddIp.exptAtTwo_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 fault classification: audited {declarations.size} declarations"
