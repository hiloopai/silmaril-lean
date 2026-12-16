module

import all Silmaril.Proofs.SSA.SSAClosurePaths.Alignment
import all Silmaril.Proofs.SSA.SSAClosurePaths.Anf
import all Silmaril.Proofs.SSA.SSAClosurePaths.Block
import all Silmaril.Proofs.SSA.SSAClosurePaths.Collect
import all Silmaril.Proofs.SSA.SSAClosurePaths.Cuts
import all Silmaril.Proofs.SSA.SSAClosurePaths.Dispatcher
import all Silmaril.Proofs.SSA.SSAClosurePaths.Edges
import all Silmaril.Proofs.SSA.SSAClosurePaths.Events
import all Silmaril.Proofs.SSA.SSAClosurePaths.Examples
import all Silmaril.Proofs.SSA.SSAClosurePaths.Fields
import all Silmaril.Proofs.SSA.SSAClosurePaths.File
import all Silmaril.Proofs.SSA.SSAClosurePaths.Finite
import all Silmaril.Proofs.SSA.SSAClosurePaths.Graph
import all Silmaril.Proofs.SSA.SSAClosurePaths.Groups
import all Silmaril.Proofs.SSA.SSAClosurePaths.Guard
import all Silmaril.Proofs.SSA.SSAClosurePaths.Infinite
import all Silmaril.Proofs.SSA.SSAClosurePaths.Loop
import all Silmaril.Proofs.SSA.SSAClosurePaths.Plan
import all Silmaril.Proofs.SSA.SSAClosurePaths.Progress
import all Silmaril.Proofs.SSA.SSAClosurePaths.Registers
import all Silmaril.Proofs.SSA.SSAClosurePaths.Segments
import all Silmaril.Proofs.SSA.SSAClosurePaths.Simulation
import all Silmaril.Proofs.SSA.SSAClosurePaths.Source
import all Silmaril.Proofs.SSA.SSAClosurePaths.Stack
import all Silmaril.Proofs.SSA.SSAClosurePaths.Strict
import all Silmaril.Proofs.SSA.SSAClosurePaths.Terms
import all Silmaril.Proofs.SSA.SSAClosurePaths.Transfer
import all Silmaril.Proofs.SSA.SSAClosurePaths.Write
import all Silmaril.SSA.SSAClosurePaths.Defs
import all Silmaril.SSA.SSAClosurePaths.Effects.Defs
import all Silmaril.SSA.SSAClosurePaths.Effects.Thms
import all Silmaril.SSA.SSAClosurePaths.Examples.Defs
import all Silmaril.SSA.SSAClosurePaths.Examples.Thms
import all Silmaril.SSA.SSAClosurePaths.Finite.Defs
import all Silmaril.SSA.SSAClosurePaths.Finite.Thms
import all Silmaril.SSA.SSAClosurePaths.Graph.Defs
import all Silmaril.SSA.SSAClosurePaths.Graph.Thms
import all Silmaril.SSA.SSAClosurePaths.Infinite.Defs
import all Silmaril.SSA.SSAClosurePaths.Infinite.Thms
import all Silmaril.SSA.SSAClosurePaths.Progress.Defs
import all Silmaril.SSA.SSAClosurePaths.Progress.Thms
import all Silmaril.SSA.SSAClosurePaths.Registers.Defs
import all Silmaril.SSA.SSAClosurePaths.Registers.Thms
import all Silmaril.SSA.SSAClosurePaths.Schedule.Defs
import all Silmaril.SSA.SSAClosurePaths.Schedule.Thms
import all Silmaril.SSA.SSAClosurePaths.Source.Defs
import all Silmaril.SSA.SSAClosurePaths.Source.Thms
import all Silmaril.SSA.SSAClosurePaths.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the ordinary SSA execution paths. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSAClosurePaths).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSAClosurePaths).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No SSA path declarations audited"
  logInfo m!"Checked {checked} SSA path declarations. Dependencies include {seen.toList}."
