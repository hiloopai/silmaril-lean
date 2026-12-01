module

import all Silmaril.Formats.Email.Mime.Entity.Examples
import all Silmaril.Proofs.Formats.Email.Mime.Entity.Embedding
import all Silmaril.Proofs.Formats.Email.Mime.Entity.Multipart
import Lean

/-! Build the exact-octet witnesses and audit the transitive proof dependencies
of the entity implementation, public laws and internal embedding proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.Mime.Entity).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.Mime.Entity).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No MIME entity declarations found"
  logInfo m!"Audited {count} MIME entity declarations. Transitive axioms: {used.toList}"
