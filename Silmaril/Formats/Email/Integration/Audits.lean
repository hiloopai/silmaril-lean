module

import all Silmaril.Formats.Email.Integration.Defs
import all Silmaril.Proofs.Formats.Email.Integration.Basic
import all Silmaril.Formats.Email.Integration.Thms
import all Silmaril.Formats.Email.Integration.Examples
import Lean

/-! Audit every declaration owned by the email integration modules, including private
declarations and the examples. Check every transitive axiom against policy.toml. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let owners := [`Silmaril.Formats.Email.Integration.Defs,
    `Silmaril.Proofs.Formats.Email.Integration.Basic, `Silmaril.Formats.Email.Integration.Thms,
    `Silmaril.Formats.Email.Integration.Examples]
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owners.contains owner do continue
    seen := seen.insert owner
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  for owner in owners do
    unless seen.contains owner do throwError "No declarations found in {owner}"
  logInfo m!"Audited {count} email integration declarations. Transitive axioms: {used.toList}"
