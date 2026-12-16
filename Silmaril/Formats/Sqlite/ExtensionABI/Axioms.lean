module

import all Silmaril.Formats.Sqlite.ExtensionABI.Examples
import all Silmaril.Formats.Sqlite.ExtensionABI.Normal
import all Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Examples
import all Silmaril.Formats.Sqlite.ExtensionABI.Checks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for SQLite C object layouts. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Formats.Sqlite.ExtensionABI, `Silmaril.Proofs.Formats.Sqlite.ExtensionABI]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No SQLite extension ABI declarations found"
  logInfo m!"Checked transitive axioms of {checked} SQLite extension ABI declarations"
