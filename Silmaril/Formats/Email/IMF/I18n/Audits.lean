module

import all Silmaril.Formats.Email.IMF.I18n.Defs
import all Silmaril.Formats.Email.IMF.I18n.MessageGlobal
import all Silmaril.Formats.Email.IMF.I18n.Thms
import all Silmaril.Formats.Email.IMF.I18n.Examples
import all Silmaril.Proofs.Formats.Email.IMF.I18n.Basic
import Lean

/-! Check the transitive axioms of the profile, proofs and witnesses. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.IMF.I18n).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.IMF.I18n).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No RFC 6532 declarations found"
  logInfo m!"Audited {count} RFC 6532 declarations. Transitive axioms: {used.toList}"
