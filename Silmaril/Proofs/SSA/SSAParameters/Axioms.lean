module

import all Silmaril.Proofs.SSA.SSAParameters.Dispatch
import all Silmaril.Proofs.SSA.SSAParameters.Escape
import all Silmaril.Proofs.SSA.SSAParameters.Evaluation
import all Silmaril.Proofs.SSA.SSAParameters.Higher
import all Silmaril.Proofs.SSA.SSAParameters.Invariant
import all Silmaril.Proofs.SSA.SSAParameters.Ordinary
import all Silmaril.Proofs.SSA.SSAParameters.Parameters
import all Silmaril.Proofs.SSA.SSAParameters.Prune
import all Silmaril.Proofs.SSA.SSAParameters.Strengthen
import all Silmaril.SSA.SSAParameters.Defs
import all Silmaril.SSA.SSAParameters.Dispatch.Defs
import all Silmaril.SSA.SSAParameters.Dispatch.Thms
import all Silmaril.SSA.SSAParameters.Evaluation.Defs
import all Silmaril.SSA.SSAParameters.Evaluation.Thms
import all Silmaril.SSA.SSAParameters.Examples.Defs
import all Silmaril.SSA.SSAParameters.Examples.Higher.Defs
import all Silmaril.SSA.SSAParameters.Examples.Higher.Thms
import all Silmaril.SSA.SSAParameters.Examples.Thms
import all Silmaril.SSA.SSAParameters.Higher.Defs
import all Silmaril.SSA.SSAParameters.Higher.Thms
import all Silmaril.SSA.SSAParameters.Invariant.Defs
import all Silmaril.SSA.SSAParameters.Invariant.Thms
import all Silmaril.SSA.SSAParameters.Ordinary.Defs
import all Silmaril.SSA.SSAParameters.Ordinary.Thms
import all Silmaril.SSA.SSAParameters.Plan.Thms
import all Silmaril.SSA.SSAParameters.Prune.Defs
import all Silmaril.SSA.SSAParameters.Prune.Thms
import all Silmaril.SSA.SSAParameters.Strengthen.Defs
import all Silmaril.SSA.SSAParameters.Strengthen.Thms
import all Silmaril.SSA.SSAParameters.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the SSA parameter and label-passing topic. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSAParameters).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSAParameters).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No SSAParameters declarations audited"
  logInfo m!"Checked {checked} SSAParameters declarations. Dependencies include {seen.toList}."
