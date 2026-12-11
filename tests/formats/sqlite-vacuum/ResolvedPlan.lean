module

import Lean.Data.Json
import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite

open Vacuum.ResolvedPlan Vacuum in
/-- The callback uses the existing oracle for the indexed refusal controls.
Each unindexed file is independently bound with empty observations. -/
private def denseRowids (metadata : System.FilePath → IO Metadata) (dir : System.FilePath) :
    IO Unit := do
  let bytes := fun (name : String) => do
    return Bytes.mk (← IO.FS.readBinFile (dir / name))
  for name in ["one", "duplicates", "shadow", "empty"] do
    let v ← IO.ofExcept ((verify (← bytes name) []).mapError reprStr)
    let stock ← bytes (name ++ "-stock")
    let c ← IO.ofExcept ((DenseRowid.replay v stock [] none).mapError reprStr)
    if name == "empty" then
      unless c.old.rows.isEmpty && c.fresh.rows.isEmpty do throw (IO.userError "expected zero rows")
      let _ ← IO.ofExcept ((replay v stock []).mapError reprStr)
    else
      let .error (.vacuum .transition) := replay v stock []
        | throw (IO.userError s!"exact replay accepted renumbering on {name}")
    let .error .into := DenseRowid.replay v stock [] (some "dest")
      | throw (IO.userError "accepted INTO intent for otherwise valid bytes")
  let one ← IO.ofExcept ((verify (← bytes "one") []).mapError reprStr)
  let .error .into := DenseRowid.replay one (← bytes "one-into") [] (some "one-into")
    | throw (IO.userError "accepted stock INTO")
  let .error .transition := DenseRowid.replay one (← bytes "resized") [] none
    | throw (IO.userError "accepted a resized result")
  let .error (.verification (.binding (.declaration _))) :=
      DenseRowid.replay one (← bytes "spelling") [] none
    | throw (IO.userError "accepted noncanonical output SQL")
  for name in ["extra", "auto"] do
    let .error .profile := DenseRowid.replay one (← bytes name) [] none
      | throw (IO.userError s!"expected profile refusal for {name}")
  for (src, dst) in [("one", "value-edit"), ("one", "sparse-edit"),
      ("duplicates", "reordered"), ("duplicates", "dropped"), ("gap", "gap-stock"),
      ("alias", "alias-edit"), ("indexed", "index-edit"),
      ("alias", "alias-stock"), ("indexed", "indexed-stock")] do
    let old ← if src == "indexed" then metadata (dir / src) else pure []
    let v ← IO.ofExcept ((verify (← bytes src) old).mapError reprStr)
    let fresh ← if src == "indexed" then metadata (dir / dst) else pure []
    let out ← bytes dst
    let w ← IO.ofExcept ((verify out fresh).mapError reprStr)
    unless decide (DenseRowid.Headers v.db.image.header w.db.image.header ∧
        v.declarations = w.declarations) do throw (IO.userError s!"wrong control headers or DDL: {dst}")
    if src == "alias" || src == "indexed" then
      let .error .profile := DenseRowid.replay v out fresh none
        | throw (IO.userError s!"expected source profile refusal: {src}")
      let .error .profile := DenseRowid.replay one out fresh none
        | throw (IO.userError s!"expected output profile refusal: {dst}")
    else
      if src == "gap" then
        let some a := DenseRowid.single? v | throw (IO.userError "expected single source")
        let some b := DenseRowid.single? w | throw (IO.userError "expected single output")
        unless a.entry.rowid != b.entry.rowid && decide (DenseRowid.Ranked a.rows b.rows) do
          throw (IO.userError "expected dense user keys and changed catalog rowid")
      let .error .transition := DenseRowid.replay v out fresh none
        | throw (IO.userError s!"accepted changed rows or catalog: {dst}")
  IO.println "dense rowid replay and refusal controls passed"

open Vacuum.ResolvedPlan

private def fields (line : String) : Except String (List Value) := do
  let values ← (← Lean.Json.parse line).getArr?
  values.toList.mapM fun
    | .null => pure .null
    | .str s => pure (.text s)
    | j => do
      let i ← j.getInt?
      unless (Int64.ofInt i).toInt == i do throw "integer out of range"
      return .integer (Int64.ofInt i)

/-- One explicit index in these fixtures. Ask SQLite for the actual
catalog, summary and every xinfo row, including the auxiliary locator. -/
private def metadata (shell : String) (path : System.FilePath) : IO Metadata := do
  let query := "
    SELECT json_array(type,name,tbl_name,rootpage,sql) FROM sqlite_schema WHERE name='tv';
    SELECT json_array('t',name,[unique],origin,partial) FROM pragma_index_list('t');
    SELECT json_array('tv',seqno,cid,name,[desc],coll,[key]) FROM pragma_index_xinfo('tv')
      ORDER BY seqno;"
  let text ← IO.Process.run {
    cmd := shell
    args := #["-batch", "-readonly", "-bail", "-init", "/dev/null", path.toString, query] }
  let rows ← IO.ofExcept ((text.trimAscii.toString.splitOn "\n").mapM fields)
  let catalog :: summary :: terms := rows | throw (IO.userError "missing index metadata")
  return [⟨catalog, summary, terms⟩]

public def main (args : List String) : IO Unit := do
  let [shell, folder] := args | throw (IO.userError "expected pinned shell and scratch directory")
  let dir := System.FilePath.mk folder
  denseRowids (metadata shell) dir
  for name in ["ordinary", "mapped"] do
    let path := dir / name
    let bytes : Bytes := ⟨← IO.FS.readBinFile path⟩
    let old ← metadata shell path
    let before ← IO.ofExcept ((verify bytes old).mapError reprStr)
    let out ← IO.ofExcept ((propose before).mapError reprStr)
    let dest := dir / (name ++ "-out")
    IO.FS.withFile dest .writeNew fun f => f.write out.data
    let fresh ← metadata shell dest
    let plan ← IO.ofExcept ((replay before out fresh).mapError reprStr)
    for trees in [before.snapshot.forest.trees, plan.after.snapshot.forest.trees] do
      unless trees.any (fun a => a.family == .index && !a.overflowClaims.isEmpty &&
          a.tree.pagesEvidence.any (·.kind.isInterior)) do throw (IO.userError "expected spilled index")
    let .error (.binding (.observation "tv")) := replay before out old
      | throw (IO.userError "accepted stale root")
    if name == "ordinary" then
      let .error (.binding (.observation "tv")) := verify bytes []
        | throw (IO.userError "accepted missing metadata")
      let .error (.binding (.observation "tv")) := replay before out (fresh ++ fresh)
        | throw (IO.userError "accepted duplicate output metadata")
      let .error (.vacuum (.stopped (.tree 1 (.limit .pageLimit)))) :=
          verify bytes old { maxPages := 0 } | throw (IO.userError "lost resource stop")
      let other := dir / "different"
      let v ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile other⟩ (← metadata shell other)).mapError reprStr)
      unless v.db.image.header == before.db.image.header && v.db.observation != before.db.observation do
        throw (IO.userError "expected distinct valid rows with identical headers")
      let .error (.vacuum .transition) := replay v out fresh
        | throw (IO.userError "accepted a different valid database")
      let bad := dir / "stale-index"
      let .error (.vacuum (.issues _)) := replay before ⟨← IO.FS.readBinFile bad⟩ (← metadata shell bad)
        | throw (IO.userError "accepted a quick-clean stale index")
  let wider := dir / "explicit-asc"
  let .error (.binding (.syntax "tv")) := verify ⟨← IO.FS.readBinFile wider⟩ (← metadata shell wider)
    | throw (IO.userError "accepted noncanonical ASC syntax")
  let src := dir / "stock"
  let dst := dir / "stock-after"
  let before ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile src⟩ (← metadata shell src)).mapError reprStr)
  let _ ← IO.ofExcept ((replay before ⟨← IO.FS.readBinFile dst⟩ (← metadata shell dst)).mapError reprStr)
  -- A table-only catalog needs no witnesses. The stock result checks
  -- cleanly on its own but renumbers implicit rowids in this example.
  let plain ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile (dir / "plain")⟩ []).mapError reprStr)
  let out ← IO.ofExcept ((propose plain).mapError reprStr)
  let _ ← IO.ofExcept ((replay plain out []).mapError reprStr)
  IO.FS.withFile (dir / "plain-out") .writeNew fun f => f.write out.data
  let .error (.vacuum .transition) := replay plain ⟨← IO.FS.readBinFile (dir / "plain-stock")⟩ []
    | throw (IO.userError "expected implicit rowid renumbering to fail preservation")
