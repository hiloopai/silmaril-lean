module

import Silmaril.ProofFormats.ProblemRepresentation.Examples
import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Examples
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.ProofFormats.ProblemRepresentation).isPrefixOf owner ||
        (`Silmaril.Proofs.ProofFormats.ProblemRepresentation).isPrefixOf owner do
      continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    checked := checked + 1
  if checked == 0 then throwError "No problem representation declarations audited"
  logInfo m!"Audited {checked} problem representation declarations for transitive axioms"
