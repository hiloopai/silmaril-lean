module

import Lean
import Silmaril.Machine.BNIL.VeIR.Thms
import Silmaril.Proofs.Machine.BNIL.Examples

open Lean
open Silmaril.Machine.BNIL.VeIR
open Silmaril.Proofs.Machine.BNIL.Simulation.Examples

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``runInvocations_ok, ``runInvocations_trap, ``successful_wire, ``trap_wire,
      ``trace_bound, ``lower_of_checks, ``trial_simulates, ``trap_simulates,
      ``boundary_simulates, ``deadCycle_rejected] do
    let used ← collectAxioms decl
    logInfo m!"{decl} depends on {used}"
    for name in used do
      unless allowed.contains name do
        throwError "{decl} depends on disallowed axiom {name}"
