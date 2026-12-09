module

import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Thms
import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult

example : Source.observations.all (fun (linear, entry, state, miss, expected) =>
    decide (selectResult linear entry state miss = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``select_equation, ``select_present, ``Rip.logapp_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 cached address result: audited {declarations.size} declarations"
