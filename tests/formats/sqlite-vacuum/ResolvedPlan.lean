module

import Lean.Data.Json
import Silmaril.Formats.Sqlite.Vacuum.CatalogOrder.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Sqlite.Vacuum.CatalogOrder.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Vacuum.ResolvedPlan

private def fields (j : Lean.Json) : Except String (List Value) := do
  (← j.getArr?).toList.mapM fun
    | .null => pure .null
    | .str s => pure (.text s)
    | x => do
      let i ← x.getInt?
      unless (Int64.ofInt i).toInt == i do throw "integer overflow"
      return .integer (Int64.ofInt i)

private def parse (s : String) : Except String Metadata := do
  if s.isEmpty then return []
  (s.trimAscii.toString.splitOn "\n").mapM fun line => do
    let [row, summary, terms] := (← (← Lean.Json.parse line).getArr?).toList
      | throw "bad metadata"
    return ⟨← fields row, ← fields summary, ← (← terms.getArr?).toList.mapM fields⟩

/-- Ask SQLite for every summary and ordered xinfo row in the same
read-only statement as the catalog lookup. Binding checks coverage. -/
private def metadata (shell : String) (db : System.FilePath) : IO Metadata := do
  let q := "
    select json_array(
      json_array(s.type,s.name,s.tbl_name,s.rootpage,s.sql),
      json_array(s.tbl_name,l.name,l.[unique],l.origin,l.partial),
      json((select json_group_array(json_array(s.name,x.seqno,x.cid,x.name,x.[desc],x.coll,x.[key])
                                    order by x.seqno) from pragma_index_xinfo(s.name) x)))
    from sqlite_schema s join pragma_index_list(s.tbl_name) l on l.name=s.name
    where s.type='index' order by s.name;"
  let args := #["-batch", "-readonly", "-bail", "-init", "/dev/null", db.toString, q]
  IO.ofExcept (parse (← IO.Process.run { cmd := shell, args }))

private def resize (shell : String) (dir : System.FilePath) (name : String)
    (mode : Vacuum.WholePlan.Mode) (size : Nat) : IO Unit := do
  let src := dir / name
  let old ← metadata shell src
  let before ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile src⟩ old).mapError reprStr)
  let out ← IO.ofExcept ((proposeMode before mode (some size)).mapError reprStr)
  let dst := dir / (name ++ "-resized")
  IO.FS.withFile dst .writeNew fun f => f.write out.data
  let fresh ← metadata shell dst
  let _ ← IO.ofExcept ((replayMode before out fresh.reverse mode (some size)).mapError reprStr)
  let .error (.binding (.observation "tv")) := replayMode before out old mode (some size)
    | throw (IO.userError "accepted old metadata after relocation")
  if name == "wide" then
    let [tv, _] := fresh | throw (IO.userError "expected two fresh witnesses")
    let [_, tw] := old | throw (IO.userError "expected two input witnesses")
    let .error (.binding (.observation "tw")) := replayMode before out [tv, tw] mode (some size)
      | throw (IO.userError "accepted one stale witness among two")
    let .error (.vacuum .transition) := replayMode before out fresh mode (some 8192)
      | throw (IO.userError "accepted wrong page size")
    let .error (.vacuum .transition) :=
      replayMode before out fresh (Vacuum.WholePlan.modeOf before.db.image.header) (some size)
      | throw (IO.userError "accepted wrong mode")
    let .error (.vacuum .transition) := replay before out fresh
      | throw (IO.userError "default replay accepted resize")
    let .error (.rebuild (.unsupported _)) := proposeMode before mode (some 513)
      | throw (IO.userError "proposed invalid geometry")
    let .error (.vacuum (.rebuild (.unsupported _))) := replayMode before out fresh mode (some 513)
      | throw (IO.userError "replayed invalid geometry")
  let ref := dir / (name ++ "-target")
  let _ ← IO.ofExcept ((replayMode before ⟨← IO.FS.readBinFile ref⟩ (← metadata shell ref)
    mode (some size)).mapError reprStr)

/-- The pragma can commit before VACUUM starts, even on reassignment.
Resolve all three closed snapshots separately. -/
private def pragmaPreimages (shell : String) (dir : System.FilePath) : IO Unit := do
  let modes : List Vacuum.WholePlan.Mode := [.off, .full, .incremental]
  for i in List.range 3 do
    let src := dir / s!"mode-{i}"
    let early ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile src⟩ (← metadata shell src)).mapError reprStr)
    for (mode, j) in modes.zipIdx do
      let start := dir / s!"mode-{i}-{j}-start"
      let dst := dir / s!"mode-{i}-{j}"
      let prior ← metadata shell start
      let v ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile start⟩ prior).mapError reprStr)
      let out : Bytes := ⟨← IO.FS.readBinFile dst⟩
      let fresh ← metadata shell dst
      let _ ← IO.ofExcept ((replayMode v out fresh mode).mapError reprStr)
      if (i == 0) != (j == 0) then
        let .error (.binding (.observation "tv")) := replayMode v out prior mode
          | throw (IO.userError s!"expected relocated index on {i} → {j}")
      if i != 0 && j != 0 then
        let .error (.vacuum .transition) := replayMode early out fresh mode
          | throw (IO.userError s!"expected pre-pragma refusal on {i} → {j}")
      else
        let _ ← IO.ofExcept ((replayMode early out fresh mode).mapError reprStr)

/-- Each successful verification contains the full unlimited empty verdict for
its independently bound snapshot. Catalog order must survive report reordering. -/
private def fourTables (shell : String) (dir : System.FilePath) : IO Unit := do
  let src := dir / "four-before"
  let source : Bytes := ⟨← IO.FS.readBinFile src⟩
  let old ← metadata shell src
  let before ← IO.ofExcept ((verify source old).mapError reprStr)
  let out ← IO.ofExcept ((proposeMode before .incremental).mapError reprStr)
  IO.FS.withFile (dir / "four-native") .writeNew fun f => f.write out.data
  for name in ["four-native", "four-stock"] do
    let dst := dir / name
    let bytes : Bytes := ⟨← IO.FS.readBinFile dst⟩
    let fresh ← metadata shell dst
    let _ ← IO.ofExcept ((replayMode before bytes fresh .incremental).mapError reprStr)
    for (index, i) in ["av", "bv", "cv", "dv"].zipIdx do
      let some prior := old[i]? | throw (IO.userError "missing original index")
      let some current := fresh[i]? | throw (IO.userError "missing relocated index")
      let .error (.binding (.observation a)) :=
          replayMode before bytes (fresh.set i prior) .incremental
        | throw (IO.userError s!"{name}: expected refusal of old {index}")
      let .error (.binding (.observation b)) := verify source (old.set i current)
        | throw (IO.userError s!"source: expected refusal of relocated {index}")
      unless a == index && b == index do throw (IO.userError "wrong index refusal")
  let bad := dir / "four-damaged"
  let .error (.vacuum (.issues ⟨[.missing "av" 4], 1⟩)) :=
      replayMode before ⟨← IO.FS.readBinFile bad⟩ (← metadata shell bad) .incremental
    | throw (IO.userError "expected one full-check issue on av")

/-- Keep the original interleaved catalog. Compare against a separate
tables-first preimage made by ordinary stock VACUUM. -/
private def twoIndexes (shell : String) (dir : System.FilePath) : IO Unit := do
  let limits : BTree.Wire.Tree.Limits :=
    { maxPages := 32, maxDepth := 4, maxPayloadBytes := 4096, maxOverflowPages := 8 }
  for name in ["four-negative", "four-ordered"] do
    let src := dir / name
    let old ← metadata shell src
    let before ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile src⟩ old limits).mapError reprStr)
    let .ok ⟨[], 0⟩ := before.plan.check .quick .unlimited
      | throw (IO.userError "expected clean quick check on source")
    let native ← IO.ofExcept ((proposeMode before .incremental).mapError reprStr)
    IO.FS.withFile (dir / (name ++ "-native")) .writeNew fun f => f.write native.data
    for suffix in ["-native", "-stock"] do
      let dst := dir / (name ++ suffix)
      let out : Bytes := ⟨← IO.FS.readBinFile dst⟩
      let fresh ← metadata shell dst
      let after ← IO.ofExcept ((verify out fresh limits).mapError reprStr)
      let .ok ⟨[], 0⟩ := after.plan.check .quick .unlimited
        | throw (IO.userError "expected clean quick check on output")
      let result := replayMode before out fresh .incremental
      if name == "four-negative" && suffix == "-stock" then
        let .error (.vacuum .transition) := result
          | throw (IO.userError "accepted reordered stock catalog")
        unless before.db.observation != after.db.observation &&
            decide (before.declarations ≠ after.declarations ∧
              before.declarations.Perm after.declarations) do
          throw (IO.userError "expected both ordered comparisons to fail")
        -- Diagnose the refusal only. Compare the raw user keys, record
        -- bytes and complete index records for each named object.
        let left := before.db.observation
        let right := after.db.observation
        unless { right with objects := left.objects } == left &&
            left.objects.length == right.objects.length do
          throw (IO.userError "changed observation metadata or object count")
        for a in left.objects do
          let some b := right.objects.find? (·.name == a.name)
            | throw (IO.userError s!"missing object {a.name}")
          unless { b with rowid := a.rowid } == a do
            throw (IO.userError s!"changed contents or declaration of {a.name}")
      else
        let _ ← IO.ofExcept (result.mapError reprStr)
      for (index, i) in ["ta", "tz", "ub"].zipIdx do
        let some prior := old[i]? | throw (IO.userError "missing input witness")
        let .error (.binding (.observation bad)) :=
            replayMode before out (fresh.set i prior) .incremental
          | throw (IO.userError s!"accepted relocated {index}")
        unless bad == index do throw (IO.userError "wrong binding refusal")
    if name == "four-ordered" then
      let bad := dir / "four-two-damaged"
      let bytes : Bytes := ⟨← IO.FS.readBinFile bad⟩
      let fresh ← metadata shell bad
      let snapshot ← IO.ofExcept ((Integrity.WholeImage.read bytes limits).mapError reprStr)
      let plan ← IO.ofExcept ((Integrity.Resolved.bind snapshot fresh).mapError reprStr)
      let .ok ⟨[], 0⟩ := plan.check .quick .unlimited
        | throw (IO.userError "expected same index counts")
      let .error (.vacuum (.issues ⟨[.missing "ta" 3, .missing "tz" 3], 2⟩)) :=
          replayMode before bytes fresh .incremental
        | throw (IO.userError "expected ordered full-check issues on both indexes")

open Vacuum in
private def catalogOrder (shell : String) (dir : System.FilePath) : IO Unit := do
  let limits : BTree.Wire.Tree.Limits := ⟨32, 4, 4096, 8⟩
  let src := dir / "four-negative"
  let old ← metadata shell src
  let original ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile src⟩ old limits).mapError reprStr)
  for name in ["four-negative", "four-ordered", "swap", "cross", "tables"] do
    let path := dir / name
    let before ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile path⟩ (← metadata shell path) limits).mapError reprStr)
    let dst := dir / (name ++ "-stock")
    let bytes : Bytes := ⟨← IO.FS.readBinFile dst⟩
    let fresh ← metadata shell dst
    let c ← IO.ofExcept ((CatalogOrder.replay before bytes fresh none).mapError reprStr)
    let fromKeys := if name == "four-ordered" then CatalogOrder.dense else [1,2,3,7,4,5,6]
    unless c.keyMap == fromKeys.zip CatalogOrder.dense &&
        c.pairs.all (fun (a, b) => a.root != b.root) do throw (IO.userError "wrong mapping")
    if name == "four-negative" then
      let atKey := fun xs k => (CatalogOrder.lookup xs k).map (·.identity.name)
      let left := CatalogOrder.slots before
      let right := CatalogOrder.slots c.after
      unless CatalogOrder.dense.filter (fun k => atKey left k != atKey right k) == [4,5,6,7] &&
          atKey left 4 == some "tz" && atKey right 4 == some "w" && atKey right (-1) == none do
        throw (IO.userError "unexpected signed catalog lookup")
      let .error .into := CatalogOrder.replay before bytes fresh (some "dst")
        | throw (IO.userError "accepted INTO")
      let .error (.verification (.binding (.observation _))) := CatalogOrder.replay before bytes old none
        | throw (IO.userError "accepted stale metadata")
      let off := dir / "four-ordered"
      let .error .profile := CatalogOrder.replay before ⟨← IO.FS.readBinFile off⟩ (← metadata shell off) none
        | throw (IO.userError "accepted NONE output")
      let gap := dir / "gap"
      let g ← IO.ofExcept ((verify ⟨← IO.FS.readBinFile gap⟩ (← metadata shell gap) limits).mapError reprStr)
      let .error .profile := CatalogOrder.replay g bytes fresh none
        | throw (IO.userError "accepted catalog gap")
    else
      if name != "four-ordered" then
        -- All records and headers fit. Only the permutation is wrong for original.
        unless decide (CatalogOrder.Headers original.db c.after.db ∧
            ((CatalogOrder.slots original).map CatalogOrder.Slot.identity).Perm
              ((CatalogOrder.slots c.after).map CatalogOrder.Slot.identity)) do
          throw (IO.userError "wrong-permutation control changed contents or headers")
      -- The tables-first control instead has the wrong counters for original.
      let .error .transition := CatalogOrder.replay original bytes fresh none
        | throw (IO.userError s!"accepted {name} for original")
      let .error (.vacuum .transition) := replayMode original bytes fresh .incremental
        | throw (IO.userError "unexpected exact replay")
  for name in ["payload-stock", "suffix-stock", "four-negative-native"] do
    let path := dir / name
    let bytes : Bytes := ⟨← IO.FS.readBinFile path⟩
    let fresh ← metadata shell path
    let after ← IO.ofExcept ((verify bytes fresh limits).mapError reprStr)
    unless decide (CatalogOrder.Headers original.db after.db) do throw (IO.userError "wrong headers")
    let .error .transition := CatalogOrder.replay original bytes fresh none
      | throw (IO.userError s!"accepted {name}")
  let bad := dir / "four-two-damaged"
  let .error (.verification (.vacuum (.issues _))) :=
      CatalogOrder.replay original ⟨← IO.FS.readBinFile bad⟩ (← metadata shell bad) none
    | throw (IO.userError "lost full-check refusal")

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
  resize shell dir "stock" .off 65536
  resize shell dir "wide" .incremental 512
  resize shell dir "reserve" .full 512
  pragmaPreimages shell dir
  fourTables shell dir
  twoIndexes shell dir
  catalogOrder shell dir
