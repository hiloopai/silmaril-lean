module

import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Defs

open Silmaril.Formats.Sqlite
open Vacuum.WholePlan

private def schema : Integrity.Report.Schema where
  interp := fun
    | "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,payload)" =>
      some (.table ⟨"t", 3, some 0, [1], [], []⟩)
    | "CREATE INDEX tv ON t(v,v,v,v,v,v,v,v,v,v,v,v,v,v)" =>
      some (.index ⟨"tv", "t", List.replicate 14 1, false⟩)
    | _ => none
  columnNames := fun _ => ["id", "v", "payload"]
  constraints := fun _ _ => some true

public def main (args : List String) : IO Unit := do
  let [src, dest, other, stale] := args | throw (IO.userError "expected four scratch paths")
  let bytes : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile src⟩
  let .error (.stopped (.tree 1 (.limit .pageLimit))) := prepare schema bytes { maxPages := 0 }
    | throw (IO.userError "lost page limit")
  let .error (.stopped (.unsupported _)) := prepare { schema with interp := fun _ => none } bytes
    | throw (IO.userError "admitted unknown declaration")
  let plan ← IO.ofExcept ((prepare schema bytes).mapError reprStr)
  let .error (.issues _) := finish plan.before ⟨← IO.FS.readBinFile stale⟩
    | throw (IO.userError "lost index disagreement")
  let different ← IO.ofExcept ((prepare schema ⟨← IO.FS.readBinFile other⟩).mapError reprStr)
  unless different.after.db.image.header == plan.after.db.image.header &&
      different.after.db.observation != plan.after.db.observation do
    throw (IO.userError "expected only a content difference")
  let .error .transition := finish plan.before different.bytes
    | throw (IO.userError "accepted a different valid database")
  for trees in [plan.before.checked.snapshot.forest.trees, plan.after.checked.snapshot.forest.trees] do
    unless trees.any (fun a => a.family == .index && !a.overflowClaims.isEmpty &&
        a.tree.pagesEvidence.any (·.kind.isInterior)) do throw (IO.userError "expected spilled index")
  IO.FS.withFile dest .writeNew fun out => out.write plan.bytes.data
