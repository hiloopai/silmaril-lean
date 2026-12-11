module

import Silmaril.Formats.Sqlite.Vacuum.CatalogRowid.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.CatalogRowid.Defs
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum Vacuum.ResolvedPlan in
private def catalogRowids (metadata : System.FilePath → IO Metadata) (dir : System.FilePath) :
    IO Unit := do
  let path := fun (name : String) => dir / ("catalog-" ++ name)
  let bytes := fun (name : String) => do return Bytes.mk (← IO.FS.readBinFile (path name))
  let cases : List (String × List (Int × Int) × List (Nat × Nat)) :=
    [("one", [(2,1)], [(3,2)]), ("indexed", [(2,1),(3,2)], [(3,2),(4,3)]),
     ("interior-gap", [(1,1),(3,2)], [(2,2),(4,3)])]
  for (name, keys, roots) in cases do
    let old ← if name == "one" then pure [] else metadata (path name)
    let before ← IO.ofExcept ((verify (← bytes name) old).mapError reprStr)
    let dst := name ++ "-stock"
    let out ← bytes dst
    let fresh ← if name == "one" then pure [] else metadata (path dst)
    let c ← IO.ofExcept ((CatalogRowid.replay before out fresh none).mapError reprStr)
    unless c.keyMap == keys && c.rootMap == roots do throw (IO.userError s!"wrong maps for {name}")
    let .error (.vacuum .transition) := replay before out fresh
      | throw (IO.userError "exact replay accepted a catalog key change")
    let .error .into := CatalogRowid.replay before out fresh (some "destination")
      | throw (IO.userError "accepted INTO intent")
    if name != "one" then
      let .error (.verification (.binding (.observation "tv"))) :=
          CatalogRowid.replay before out old none
        | throw (IO.userError "accepted stale index metadata")

  -- Generate a clean [1,3] result with the very same index metadata as
  -- the [1,2] result. It is an exact proposal for a different source.
  let alt ← IO.ofExcept ((verify (← bytes "interior-gap") (← metadata (path "interior-gap"))).mapError reprStr)
  let partialBytes ← IO.ofExcept ((propose alt).mapError reprStr)
  IO.FS.withFile (path "partial") .writeNew fun f => f.write partialBytes.data
  let fresh ← metadata (path "partial")
  let exact ← IO.ofExcept ((replay alt partialBytes fresh).mapError reprStr)
  let indexed ← IO.ofExcept ((verify (← bytes "indexed") (← metadata (path "indexed"))).mapError reprStr)
  unless CatalogRowid.keys exact.after.db.observation == [1,3] &&
      CatalogRowid.withoutKeys exact.after.db.observation == CatalogRowid.withoutKeys indexed.db.observation &&
      decide (CatalogRowid.Headers indexed.db.image.header exact.after.db.image.header ∧
        indexed.declarations = exact.after.declarations) do throw (IO.userError "wrong partial control")
  let .error .transition := CatalogRowid.replay indexed partialBytes fresh none
    | throw (IO.userError "accepted partial catalog change")
  for edit in ["rekey", "value"] do
    let .error .transition := CatalogRowid.replay indexed (← bytes edit) (← metadata (path edit)) none
      | throw (IO.userError s!"accepted indexed user edit: {edit}")
  for name in ["user-rank", "resize", "two-gaps", "no-gap"] do
    let v ← IO.ofExcept ((verify (← bytes name) []).mapError reprStr)
    let .error .transition := CatalogRowid.replay v (← bytes (name ++ "-stock")) [] none
      | throw (IO.userError s!"expected transition refusal: {name}")
  let one ← IO.ofExcept ((verify (← bytes "one") []).mapError reprStr)
  for name in ["interleaved-stock", "unique", "mapped"] do
    let m ← if name == "mapped" then pure [] else metadata (path name)
    let .error .profile := CatalogRowid.replay one (← bytes name) m none
      | throw (IO.userError s!"expected profile refusal: {name}")
  IO.println "catalog rowid maps and refusal controls passed"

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
  catalogRowids (metadata shell) dir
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
