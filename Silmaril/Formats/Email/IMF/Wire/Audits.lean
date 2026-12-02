module

import all Silmaril.Formats.Email.IMF.Wire.Body
import all Silmaril.Formats.Email.IMF.Wire.Octets
import all Silmaril.Formats.Email.IMF.Wire.Lexical
import all Silmaril.Formats.Email.IMF.Wire.Framing
import all Silmaril.Formats.Email.IMF.Wire.Address
import all Silmaril.Formats.Email.IMF.Wire.Defs
import all Silmaril.Formats.Email.IMF.Wire.Thms
import all Silmaril.Formats.Email.IMF.Wire.Examples
import all Silmaril.Proofs.Formats.Email.IMF.Wire.Framing
import all Silmaril.Proofs.Formats.Email.IMF.Wire.Body
import all Silmaril.Proofs.Formats.Email.IMF.Wire.Laws
import all Silmaril.Proofs.Formats.Email.IMF.Wire.Strict
import all Silmaril.Formats.Email.IMF.Wire.Source.Defs
import all Silmaril.Formats.Email.IMF.Wire.Source.Thms
import all Silmaril.Formats.Email.IMF.Wire.Source.Examples
import all Silmaril.Proofs.Formats.Email.IMF.Wire.Source.Windows
import Lean

/-! Reject any transitive axiom outside the repository policy for declarations
owned by the concrete wire modules, including examples and implementation proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email.IMF.Wire).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email.IMF.Wire).isPrefixOf owner do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No wire declarations found"
  logInfo m!"Audited {count} wire declarations. Transitive axioms: {used.toList}"
