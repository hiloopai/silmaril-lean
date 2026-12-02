module

import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

example : Source.dispatchCases.all (fun (mode, segment, state, wide, compat, expected) =>
    decide (dispatch mode segment state wide compat = expected)) = true := by decide +kernel

example : Source.readerCases.all (fun (segment, state, expected) =>
    decide (visible segment state = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``dispatch_equation, ``visible_equation, ``visibleA_equation, ``numericEqual_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 address mode dispatch: audited {declarations.size} declarations"
