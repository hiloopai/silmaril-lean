module

import all Silmaril.Proofs.SSA.SSAOrdinary.Adjust
import all Silmaril.Proofs.SSA.SSAOrdinary.Atomic
import all Silmaril.Proofs.SSA.SSAOrdinary.Collect
import all Silmaril.Proofs.SSA.SSAOrdinary.Dead
import all Silmaril.Proofs.SSA.SSAOrdinary.Dominance
import all Silmaril.Proofs.SSA.SSAOrdinary.Examples
import all Silmaril.Proofs.SSA.SSAOrdinary.Normalize
import all Silmaril.Proofs.SSA.SSAOrdinary.Regions
import all Silmaril.Proofs.SSA.SSAOrdinary.Total
import all Silmaril.SSA.SSAOrdinary.Dead.Defs
import all Silmaril.SSA.SSAOrdinary.Dead.Thms
import all Silmaril.SSA.SSAOrdinary.Defs
import all Silmaril.SSA.SSAOrdinary.Examples.Defs
import all Silmaril.SSA.SSAOrdinary.Examples.Thms
import all Silmaril.SSA.SSAOrdinary.Paper.Defs
import all Silmaril.SSA.SSAOrdinary.Paper.Thms
import all Silmaril.SSA.SSAOrdinary.Regions.Defs
import all Silmaril.SSA.SSAOrdinary.Regions.Thms
import all Silmaril.SSA.SSAOrdinary.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the ordinary SSA comparison. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSAOrdinary).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSAOrdinary).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No ordinary SSA declarations audited"
  logInfo m!"Checked {checked} ordinary SSA declarations. Dependencies include {seen.toList}."
