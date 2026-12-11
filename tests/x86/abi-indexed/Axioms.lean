module
import Silmaril.X86.ABI
import Silmaril.X86.ABI.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.X86.ABI).isPrefixOf owner ||
        (`Silmaril.Proofs.X86.ABI).isPrefixOf owner do
      continue
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    checked := checked + 1
  if checked == 0 then throwError "No x86 ABI declarations audited"
  logInfo m!"Audited {checked} x86 ABI declarations for transitive axioms"
