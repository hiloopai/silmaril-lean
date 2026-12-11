module

import Lean.Data.Json
import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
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
