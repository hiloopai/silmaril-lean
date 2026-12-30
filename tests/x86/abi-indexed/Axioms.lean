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
  -- Filter by owning module before visiting its declarations. Use the imported
  -- names, not a namespace filter: generated and private names count too.
  for h : i in [:env.header.moduleNames.size] do
    let owner := env.header.moduleNames[i]
    unless (`Silmaril.X86.ABI).isPrefixOf owner ||
        (`Silmaril.Proofs.X86.ABI).isPrefixOf owner do
      continue
    let some data := env.header.moduleData[i]? | throwError "Missing module data for {owner}"
    for name in data.constNames do
      -- A shared declaration may occur in more than one module's data.
      let some idx := env.getModuleIdxFor? name | throwError "Missing ABI declaration {name}"
      unless idx.toNat == i do continue
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} transitively uses {axiomName}"
      checked := checked + 1
  if checked == 0 then throwError "No x86 ABI declarations audited"
  logInfo m!"Audited {checked} x86 ABI declarations for transitive axioms"
