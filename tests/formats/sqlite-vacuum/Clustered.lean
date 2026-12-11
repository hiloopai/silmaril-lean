module

import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Vacuum.Clustered

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩
private def read (dir : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (dir / name)⟩

private def interiors {f : Bytes} (v : Verified f limits) : Nat :=
  ((v.binding.tree.assembly.tree.pagesEvidence.filter (·.kind.isInterior)).map (·.cells.length)).sum

private def checkHeights (dir : System.FilePath) (src stock native : String)
    (n old fresh : Nat) : IO Unit := do
  let before ← IO.ofExcept ((verify (← read dir src) limits).mapError reprStr)
  let height := Integrity.WholeImage.height? Integrity.Tree.maxLevels
  unless before.rows.length == n && height before.binding.tree.assembly.tree == some old do
    throw (IO.userError src)
  for file in [stock, native] do
    let bytes ← read dir file
    let c ← IO.ofExcept ((replayWith .validated before bytes none).mapError reprStr)
    unless height c.after.binding.tree.assembly.tree == some fresh do throw (IO.userError file)
    if fresh != 3 then
      let .error .profile := replay before bytes none | throw (IO.userError "strict replay")
    IO.println s!"{file} rows={n}, levels {old} → {fresh}, interior records {interiors before} → {interiors c.after}"

private def checkCatalog (dir : System.FilePath) : IO Unit := do
  for name in ["1024", "altroot", "altkey"] do
    let src ← IO.ofExcept ((verify (← read dir name) limits).mapError reprStr)
    let policy := if name == "altkey" then CatalogRule.twoToOne else CatalogRule.keep
    for suffix in ["-native", "-stock"] do
      let file := name ++ suffix
      let bytes ← read dir file
      if name != "1024" then
        let .error .profile := replaySized .source src bytes none | throw (IO.userError "old rule")
      let c ← IO.ofExcept ((replayCatalog policy .source src bytes none).mapError reprStr)
      unless decide (Vacuum.InPlace.Transition src.db c.after.db) == (name != "altkey") do
        throw (IO.userError file)
      IO.println s!"{file} key {src.raw.1} → {c.after.raw.1}, root {src.binding.root} → {c.after.binding.root}"
  let src ← IO.ofExcept ((verify (← read dir "altkey") limits).mapError reprStr)
  let kept ← read dir "kept"
  let v ← IO.ofExcept ((verify kept limits).mapError reprStr)
  unless decide (Vacuum.InPlace.Transition src.db v.db) do throw (IO.userError "expected exact transition")
  let .error .profile := replayCatalog .twoToOne .source src kept none | throw (IO.userError "kept key")
  for name in ["owner", "altkey-edit"] do
    let .error .transition := replayCatalog .twoToOne .source src (← read dir name) none
      | throw (IO.userError name)

public def main (args : List String) : IO Unit := do
  let folder :: sizes := args | throw (IO.userError "expected scratch folder")
  let dir := System.FilePath.mk folder
  let before ← IO.ofExcept ((verify (← read dir "source") limits).mapError reprStr)
  let mapped ← read dir "mapped"
  let c ← IO.ofExcept ((replay before mapped none).mapError reprStr)
  unless before.db.image.header.freelistCount == 4 && interiors before == 24 &&
      interiors c.after == 22 && c.after.rows.length == 480 do throw (IO.userError "wrong tree")
  let observed := c.after.rows.map fun r => s!"{r.a}|{(r.v.map toString).getD "NULL"}|{r.b}\n"
  unless String.join observed == (← IO.FS.readFile (dir / "rows")) do throw (IO.userError "wrong rows")

  let edit ← read dir "edit"
  let v ← IO.ofExcept ((verify edit limits).mapError reprStr)
  unless v.db.image.header == c.after.db.image.header &&
      v.rows.map Schema.Clustered.Row.key == c.after.rows.map Schema.Clustered.Row.key &&
      v.rows != c.after.rows && v.binding.tree.assembly.entries != c.after.binding.tree.assembly.entries do
    throw (IO.userError "expected clean edit of the non-key interior payload")
  let .error .transition := replay before edit none | throw (IO.userError "accepted payload edit")
  let .error .transition := replay before (← read dir "counter") none | throw (IO.userError "counter")
  let .error .into := replay before mapped (some "dst") | throw (IO.userError "INTO")
  for name in ["mode", "size"] do
    let .error .profile := replay before (← read dir name) none | throw (IO.userError name)
  for name in ["order", "duplicate"] do
    let .error (.issues ⟨[.primaryOrder "t" 378], 1⟩) := replay before (← read dir name) none
      | throw (IO.userError name)
  let .error (.stopped .projection) := replay before (← read dir "null") none
    | throw (IO.userError "NULL primary term")
  let .error (.stopped (.physical (.pointerMap _))) := replay before (← read dir "map") none
    | throw (IO.userError "pointer map")
  let .error (.stopped (.physical _)) := verify (← read dir "free") limits
    | throw (IO.userError "freelist")
  checkHeights dir "source" "mapped" "native" 480 3 3
  checkHeights dir "thin" "thin-stock" "thin-native" 240 3 2
  checkHeights dir "one" "one-stock" "one-native" 1 1 1
  let thin ← IO.ofExcept ((verify (← read dir "thin") limits).mapError reprStr)
  let thinEdit ← read dir "thin-edit"
  let .ok _ := verify thinEdit limits | throw (IO.userError "expected clean two-level edit")
  let .error .transition := replayWith .validated thin thinEdit none
    | throw (IO.userError "accepted changed record after height change")
  let checked := replayWith .validated before
  let .error (.stopped (.physical (.layout 3))) := checked (← read dir "depth") none
    | throw (IO.userError "uneven depth")
  let .error (.stopped (.physical (.tree 3 (.structural (.duplicatePage 28))))) :=
      checked (← read dir "child") none | throw (IO.userError "repeated child")
  let .error (.stopped (.physical (.pointerMap _))) := checked (← read dir "parent") none
    | throw (IO.userError "wrong parent")
  let .error .transition := checked edit none | throw (IO.userError "validated payload edit")
  for name in ["mode", "size"] do
    let .error .profile := checked (← read dir name) none | throw (IO.userError name)
  for name in sizes do
    let src ← IO.ofExcept ((verify (← read dir name) limits).mapError reprStr)
    for suffix in ["-native", "-stock"] do
      let file := name ++ suffix
      let data ← read dir file
      let .error .profile := replayWith .validated src data none
        | throw (IO.userError "widened 512-byte replay")
      let r ← IO.ofExcept ((replaySized .source src data none).mapError reprStr)
      unless r.after.rows.length == 480 && toString r.after.db.image.header.pageSize == name do
        throw (IO.userError file)
      IO.println s!"{file} interior records {interiors src} → {interiors r.after}"
  let larger ← IO.ofExcept ((verify (← read dir "1024") limits).mapError reprStr)
  let .error .profile := replaySized .source before (← read dir "size") none
    | throw (IO.userError "accepted stock resize")
  let .error .profile := replaySized .source larger mapped none | throw (IO.userError "shrink")
  let .error (.stopped (.physical (.pointerMap _))) :=
      replaySized .source larger (← read dir "1024-map") none | throw (IO.userError "root map")
  let .error .transition := replaySized .source larger (← read dir "1024-edit") none
    | throw (IO.userError "accepted clean edit at larger size")
  checkCatalog dir
  IO.println "clustered in-place replay, full reports and preservation controls passed"
