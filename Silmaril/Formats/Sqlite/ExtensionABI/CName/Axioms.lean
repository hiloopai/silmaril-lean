module

import all Silmaril.Prelude.CName.Examples
import all Silmaril.Formats.Sqlite.ExtensionABI.CName.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the root metadata, shared attribute parser and both SQLite adapters. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for root in [`Silmaril.Prelude.CName, `Silmaril.Formats.Sqlite.ABI.CName,
      `Silmaril.Formats.Sqlite.ExtensionABI.CName] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found in {root}"
    logInfo m!"Audited {count} declarations in {root}"
