module

import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Thms
import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Lean

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests

open Standard Object

example : Source.phaseObservations.all (fun (state, current, updated) =>
    decide (read state = current ∧ advance state = updated)) = true := by decide +kernel

example : Source.writeObservations.all (fun (value, state, updated) =>
    decide (write value state = updated)) = true := by decide +kernel

example : Source.widthObservations.all (fun (value, result) =>
    decide (narrow value = result)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``read, ``write, ``narrow, ``advance, ``read_equation, ``readA_equation,
    ``read_of_rejected, ``write_equation, ``writeA_equation, ``fixCase_equation, ``nfix_equation,
    ``narrow_equation, ``narrow_range, ``advance_equation, ``AppView.xr_equation,
    ``InhibitWriter.xw_equation, ``InhibitWriter.setRecord_equation, ``Object.loghead_source]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 logical timestamp phase: audited {declarations.size} declarations"

end Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests
