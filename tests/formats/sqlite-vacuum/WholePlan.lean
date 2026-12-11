module

import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Maps
meta import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Maps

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

private def many : Integrity.Report.Schema := { schema with
  interp := fun sql =>
    let found := (List.range 106).find? fun n => sql == s!"CREATE INDEX i{n} ON t(v)"
    match found with
    | some n => some (.index ⟨s!"i{n}", "t", [1], false⟩)
    | none => schema.interp sql }

private def modes (dir : System.FilePath) : IO Unit := do
  let src : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile (dir / "many")⟩
  let plan ← IO.ofExcept ((prepareMode many src .incremental).mapError reprStr)
  IO.FS.withFile (dir / "many-2") .writeNew fun out => out.write plan.bytes.data
  for name in ["0", "1", "2", "empty"] do
    let src : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    if name == "1" || name == "2" then
      let bad := src.data.set! 512 5
      let .error (.stopped (.pointerMap (.entry _ _))) := prepareMode schema ⟨bad⟩ .off
        | throw (IO.userError "accepted an invalid source map")
    for (mode, i) in [Mode.off, .full, .incremental].zipIdx do
      let plan ← IO.ofExcept ((prepareMode schema src mode).mapError reprStr)
      IO.FS.withFile (dir / s!"{name}-{i}") .writeNew fun out => out.write plan.bytes.data

example {file : Silmaril.Formats.Bytes} {mode : Mode} {limits : BTree.Wire.Tree.Limits}
    (c : ModeCandidate schema file mode limits) : Vacuum.InPlace.Transition c.before.db c.after.db :=
  c.preserved

private def resize (dir : System.FilePath) : IO Unit := do
  let cases : List (String × Mode × Nat) :=
    [("0", .full, 4096), ("1", .incremental, 65536), ("2", .off, 1024),
     ("wide", .incremental, 512), ("reserve", .full, 512)]
  for (name, mode, size) in cases do
    let src : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    let plan ← IO.ofExcept ((prepareMode schema src mode {} (some size)).mapError reprStr)
    IO.FS.withFile (dir / s!"{name}-resized") .writeNew fun out => out.write plan.bytes.data
  let wide : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile (dir / "wide")⟩
  let limits : BTree.Wire.Tree.Limits := { maxPages := 24 }
  let .ok _ := verify schema wide limits | throw (IO.userError "expected source within limits")
  let .error (.stopped (.tree _ (.limit .pageLimit))) := prepareMode schema wide .off limits (some 512)
    | throw (IO.userError "lost output limit")
  let src : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile (dir / "0")⟩
  let .error (.rebuild (.unsupported _)) := prepareMode schema src .off {} (some 513)
    | throw (IO.userError "accepted invalid geometry")

public def main (args : List String) : IO Unit := do
  if let [dir, "resize"] := args then return ← resize dir
  if let [dir] := args then return ← modes dir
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
