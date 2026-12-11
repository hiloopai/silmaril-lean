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

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected scratch folder")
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
  IO.println "clustered in-place replay, full reports and preservation controls passed"
