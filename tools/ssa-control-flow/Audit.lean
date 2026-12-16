module

import all Silmaril.SSA.ControlFlow.Checks
import all Silmaril.SSA.ControlFlow.Defs
import all Silmaril.SSA.ControlFlow.Examples.Defs
import all Silmaril.SSA.ControlFlow.Examples.Fragments
import all Silmaril.SSA.ControlFlow.Examples.Thms
import all Silmaril.SSA.ControlFlow.Hoare.Defs
import all Silmaril.SSA.ControlFlow.Hoare.Observations
import all Silmaril.SSA.ControlFlow.Hoare.Thms
import all Silmaril.SSA.ControlFlow.Native.Defs
import all Silmaril.SSA.ControlFlow.Native.Thms
import all Silmaril.SSA.ControlFlow.Regions.Defs
import all Silmaril.SSA.ControlFlow.Regions.Thms
import all Silmaril.SSA.ControlFlow.Thms
import all Silmaril.Machine.Region.X86.ControlFlow.Defs
import all Silmaril.Machine.Region.X86.ControlFlow.Thms
import all Silmaril.Proofs.SSA.ControlFlow.Driver
import all Silmaril.Proofs.SSA.ControlFlow.Examples
import all Silmaril.Proofs.SSA.ControlFlow.Hoare.Observations
import all Silmaril.Proofs.SSA.ControlFlow.Hoare
import all Silmaril.Proofs.SSA.ControlFlow.Native
import all Silmaril.Proofs.SSA.ControlFlow.Regions
import all Silmaril.Proofs.Machine.Region.X86.ControlFlow
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Select by defining module so that nested namespaces, proofs
and the checks can be included in the transitive axiom audit. -/

open Lean

run_cmd do
  let roots := [`Silmaril.SSA.ControlFlow, `Silmaril.Machine.Region.X86.ControlFlow,
    `Silmaril.Proofs.SSA.ControlFlow, `Silmaril.Proofs.Machine.Region.X86.ControlFlow]
  let env := (← getEnv).setExporting false
  for root in roots do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      if root.isPrefixOf env.header.moduleNames[idx.toNat]! then
        let axioms ← collectAxioms name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
        count := count + 1
        logInfo m!"{name} {axioms}"
    if count = 0 then throwError "no declarations under {root}"
    logInfo m!"{root} checked {count} declarations"
