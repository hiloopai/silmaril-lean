module

import all Silmaril.Formats.Email.Mime.Transfer.Examples
import all Silmaril.Proofs.Formats.Email.Mime.Transfer.Basic
import all Silmaril.Proofs.Formats.Email.Mime.Transfer.QuotedPrintable
import all Silmaril.Proofs.Formats.Email.Mime.Transfer.WireDomain
import Lean

/-! Audit the transfer implementation, proofs and witnesses under the
repository's transitive axiom policy. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.Mime.Transfer).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.Mime.Transfer).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No transfer declarations found"
  logInfo m!"Audited {count} transfer declarations. Transitive axioms: {used.toList}"
