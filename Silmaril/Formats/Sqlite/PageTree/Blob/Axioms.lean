module

import all Silmaril.Formats.Sqlite.PageTree.Blob.Checks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the transitive dependencies of SQLite leaf and page-view declarations. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Formats.Sqlite.TableLeaf.Blob, `Silmaril.Formats.Sqlite.PageTree.Blob,
    `Silmaril.Formats.Sqlite.BTree.Rowid.Write.Blob, `Silmaril.Proofs.Formats.Sqlite.TableLeaf.Blob,
    `Silmaril.Proofs.Formats.Sqlite.PageTree.Blob]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[i.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No page-view declarations found"
  logInfo m!"Checked transitive axioms of {checked} SQLite page-view declarations"
