module

import all Silmaril.Formats.Sqlite.BTree.Wire.Blob.Checks
import all Silmaril.Formats.Sqlite.BTree.Wire.Blob.RowChecks
import all Silmaril.Formats.Sqlite.Wal.Wire.Blob.Checks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for SQLite physical byte images. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [
    `Silmaril.Formats.Sqlite.File.Image.Blob, `Silmaril.Proofs.Formats.Sqlite.File.Image.Blob,
    `Silmaril.Formats.Sqlite.BTree.Wire.Blob, `Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Blob,
    `Silmaril.Formats.Sqlite.Wal.Wire.Blob, `Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Blob]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No SQLite page image declarations found"
  logInfo m!"Checked transitive axioms of {checked} SQLite page image declarations"
