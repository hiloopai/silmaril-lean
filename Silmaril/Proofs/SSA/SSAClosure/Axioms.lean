module

import all Silmaril.Proofs.SSA.SSAClosure.Dispatch
import all Silmaril.Proofs.SSA.SSAClosure.Escape
import all Silmaril.Proofs.SSA.SSAClosure.Examples
import all Silmaril.Proofs.SSA.SSAClosure.Higher
import all Silmaril.Proofs.SSA.SSAClosure.Packets
import all Silmaril.Proofs.SSA.SSAClosure.Run
import all Silmaril.Proofs.SSA.SSAClosure.Runtime
import all Silmaril.Proofs.SSA.SSAClosure.Scope
import all Silmaril.Proofs.SSA.SSAClosure.Step
import all Silmaril.SSA.SSAClosure.Convert.Defs
import all Silmaril.SSA.SSAClosure.Convert.Thms
import all Silmaril.SSA.SSAClosure.Defs
import all Silmaril.SSA.SSAClosure.Examples.Defs
import all Silmaril.SSA.SSAClosure.Examples.Escape.Defs
import all Silmaril.SSA.SSAClosure.Examples.Escape.Thms
import all Silmaril.SSA.SSAClosure.Examples.Thms
import all Silmaril.SSA.SSAClosure.Higher.Defs
import all Silmaril.SSA.SSAClosure.Higher.Thms
import all Silmaril.SSA.SSAClosure.Runtime.Defs
import all Silmaril.SSA.SSAClosure.Runtime.Thms
import all Silmaril.SSA.SSAClosure.Scope.Defs
import all Silmaril.SSA.SSAClosure.Scope.Thms
import all Silmaril.SSA.SSAClosure.Semantics.Defs
import all Silmaril.SSA.SSAClosure.Semantics.Thms
import all Silmaril.SSA.SSAClosure.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the typed SSA closure conversion. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSAClosure).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSAClosure).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No SSA closure declarations audited"
  logInfo m!"Checked {checked} SSA closure declarations. Dependencies include {seen.toList}."
