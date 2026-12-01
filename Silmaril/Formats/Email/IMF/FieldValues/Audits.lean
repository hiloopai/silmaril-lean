module

import all Silmaril.Formats.Email.IMF.FieldValues.Examples
import all Silmaril.Proofs.Formats.Email.IMF.FieldValues.Laws
import Lean

/-! Reject any transitive axiom outside the repository policy for declarations
owned by the field-value modules, including the fixture and implementation proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.IMF.FieldValues).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.IMF.FieldValues).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No field-value declarations found"
  logInfo m!"Audited {count} field-value declarations. Transitive axioms: {used.toList}"
