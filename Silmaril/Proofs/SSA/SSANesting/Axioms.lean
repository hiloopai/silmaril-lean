module

import all Silmaril.SSA.SSANesting.Defs
import all Silmaril.SSA.SSANesting.Examples.Defs
import all Silmaril.SSA.SSANesting.Examples.Thms
import all Silmaril.SSA.SSANesting.Finite.Defs
import all Silmaril.SSA.SSANesting.Finite.Thms
import all Silmaril.SSA.SSANesting.Finite.Typed.Defs
import all Silmaril.SSA.SSANesting.Finite.Typed.Thms
import all Silmaril.SSA.SSANesting.Hoist.Defs
import all Silmaril.SSA.SSANesting.Hoist.Thms
import all Silmaril.SSA.SSANesting.Lexical.Defs
import all Silmaril.SSA.SSANesting.Lexical.Thms
import all Silmaril.SSA.SSANesting.Thms
import all Silmaril.SSA.SSANesting.Typed.Defs
import all Silmaril.SSA.SSANesting.Typed.Thms
import all Silmaril.Proofs.SSA.SSANesting.Examples.Diagrams
import all Silmaril.Proofs.SSA.SSANesting.Examples.Programs
import all Silmaril.Proofs.SSA.SSANesting.Finite.Check
import all Silmaril.Proofs.SSA.SSANesting.Finite.Typed.Check
import all Silmaril.Proofs.SSA.SSANesting.Graph
import all Silmaril.Proofs.SSA.SSANesting.Hoist.Normalize
import all Silmaril.Proofs.SSA.SSANesting.Lexical.Regions
import all Silmaril.Proofs.SSA.SSANesting.Restriction
import all Silmaril.Proofs.SSA.SSANesting.Typed.Interfaces
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the ordinary SSA nesting topic. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.SSA.SSANesting).isPrefixOf owner ||
        (`Silmaril.Proofs.SSA.SSANesting).isPrefixOf owner do
      continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
    checked := checked + 1
  if checked == 0 then throwError "No nesting declarations audited"
  logInfo m!"Checked {checked} nesting declarations. Dependencies include {seen.toList}."
