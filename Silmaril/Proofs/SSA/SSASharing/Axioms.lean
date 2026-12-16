module

import all Silmaril.Proofs.SSA.SSASharing.Copying
import all Silmaril.Proofs.SSA.SSASharing.Entries
import all Silmaril.Proofs.SSA.SSASharing.Examples
import all Silmaril.Proofs.SSA.SSASharing.Normalize
import all Silmaril.Proofs.SSA.SSASharing.RoundTrip
import all Silmaril.Proofs.SSA.SSASharing.Size
import all Silmaril.Proofs.SSA.SSASharing.Strict
import all Silmaril.SSA.SSASharing.Defs
import all Silmaril.SSA.SSASharing.Examples.Defs
import all Silmaril.SSA.SSASharing.Examples.Thms
import all Silmaril.SSA.SSASharing.Models.Thms
import all Silmaril.SSA.SSASharing.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the SSA sharing topic. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSASharing).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSASharing).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No sharing declarations audited"
  logInfo m!"Checked {checked} sharing declarations. Dependencies include {seen.toList}."
