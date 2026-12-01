module

import all Silmaril.Formats.Email.Schema.Defs
import all Silmaril.Formats.Email.Schema.Store
import all Silmaril.Formats.Email.Schema.Thms
import all Silmaril.Formats.Email.Schema.Examples
import all Silmaril.Proofs.Formats.Email.Schema.Store
import Lean

/-! Check transitive axiom dependencies of the schemas, proofs and examples. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.Schema).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.Schema).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No email schema declarations found"
  logInfo m!"Audited {count} email schema declarations. Transitive axioms: {used.toList}"
