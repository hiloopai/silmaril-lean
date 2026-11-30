module

import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Examples
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric).isPrefixOf owner ||
        owner == `Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric do
      continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    checked := checked + 1
  if checked == 0 then throwError "No numeric DASL declarations audited"
  logInfo m!"Audited {checked} numeric DASL declarations for transitive axioms"
