module

import all Silmaril.Formats.Email.CAS.Defs
import all Silmaril.Formats.Email.CAS.Thms
import all Silmaril.Formats.Email.CAS.Examples
import all Silmaril.Proofs.Formats.Email.CAS.Membership
import Lean

/-! Check transitive axiom dependencies of the side tables, proofs and examples. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.CAS).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.CAS).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No email CAS declarations found"
  logInfo m!"Audited {count} email CAS declarations. Transitive axioms: {used.toList}"
