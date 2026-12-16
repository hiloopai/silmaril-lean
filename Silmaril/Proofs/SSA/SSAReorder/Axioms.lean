module

import all Silmaril.Proofs.SSA.SSAReorder.Construction
import all Silmaril.Proofs.SSA.SSAReorder.Examples.Chain
import all Silmaril.Proofs.SSA.SSAReorder.Lexical.Dead
import all Silmaril.Proofs.SSA.SSAReorder.Lexical.Substitution
import all Silmaril.Proofs.SSA.SSAReorder.Names
import all Silmaril.Proofs.SSA.SSAReorder.Renaming
import all Silmaril.Proofs.SSA.SSAReorder.Scopes
import all Silmaril.Proofs.SSA.SSAReorder.Shrinking
import all Silmaril.Proofs.SSA.SSAReorder.Subtree.Agreement
import all Silmaril.Proofs.SSA.SSAReorder.Support
import all Silmaril.SSA.SSAReorder.Defs
import all Silmaril.SSA.SSAReorder.Examples.Defs
import all Silmaril.SSA.SSAReorder.Examples.Thms
import all Silmaril.SSA.SSAReorder.Lexical.Defs
import all Silmaril.SSA.SSAReorder.Lexical.Thms
import all Silmaril.SSA.SSAReorder.Subtree.Defs
import all Silmaril.SSA.SSAReorder.Subtree.Thms
import all Silmaril.SSA.SSAReorder.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the SSA reordering topic. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSAReorder).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSAReorder).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No reordering declarations audited"
  logInfo m!"Checked {checked} reordering declarations. Dependencies include {seen.toList}."
