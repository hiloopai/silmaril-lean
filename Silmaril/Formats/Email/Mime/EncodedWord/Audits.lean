module

import all Silmaril.Formats.Email.Mime.EncodedWord.Examples
import all Silmaril.Proofs.Formats.Email.Mime.EncodedWord.Basic
import Lean

/-! Audit the encoded-word modules, proofs and fixtures against the repository's
transitive axiom policy. An unexpected axiom or empty audit fails the build. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.Mime.EncodedWord).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.Mime.EncodedWord).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No encoded-word declarations found"
  logInfo m!"Audited {count} encoded-word declarations. Transitive axioms: {used.toList}"
