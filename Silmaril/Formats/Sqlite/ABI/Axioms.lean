module

import all Silmaril.Formats.Sqlite.ABI.Examples
import all Silmaril.Formats.Sqlite.ABI.Layout.Examples
import all Silmaril.Formats.Sqlite.ABI.Layout.Normal
import all Silmaril.Formats.Sqlite.ABI.Reflection.Examples
import all Silmaril.Formats.Sqlite.ABI.Checks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for SQLite C object layouts. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Formats.Sqlite.ABI, `Silmaril.Proofs.Formats.Sqlite.ABI]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No SQLite ABI declarations found"
  logInfo m!"Checked transitive axioms of {checked} SQLite ABI declarations"
