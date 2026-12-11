module

import Silmaril.Formats.Sqlite.Vacuum.Resize.Prepare
meta import Silmaril.Formats.Sqlite.Vacuum.Resize.Prepare

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum.Resize

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩
private def opt : Vacuum.Options := { pageSize? := some 1024 }

private def checkTree {file : Bytes} (v : Vacuum.Clustered.Verified file limits)
    (height interior : Nat) : IO Unit := do
  let a := v.binding.tree.assembly
  let pages := a.tree.pagesEvidence.filter (·.kind.isInterior)
  unless a.entries.length == 480 && (pages.map (·.cells.length)).sum == interior &&
      Integrity.WholeImage.height? Integrity.Tree.maxLevels a.tree == some height do
    throw (IO.userError "clustered traversal")

public def main (args : List String) : IO Unit := do
  let [folder, stage] := args | throw (IO.userError "expected scratch folder and stage")
  let dir := System.FilePath.mk folder
  let read := fun (n : String) => Bytes.mk <$> IO.FS.readBinFile (dir / n)
  let source ← read "source"
  if stage == "prepare" then
    let c ← IO.ofExcept ((prepare source limits opt none).mapError reprStr)
    IO.FS.writeBinFile (dir / "resize-native") c.bytes.data
    return
  let v ← IO.ofExcept ((Vacuum.Clustered.verify source limits).mapError reprStr)
  checkTree v 3 24
  for n in ["size", "resize-native"] do
    let b ← read n
    let r ← IO.ofExcept ((replay v b opt none).mapError reprStr)
    checkTree r.after 2 11
    let .error .profile := Vacuum.Clustered.replaySized .source v b none
      | throw (IO.userError "same-size wrapper")
    let h := r.after.db.image.header
    unless File.pointerMapPage h 206 == 2 && h.isPointerMapPage 207 &&
        Vacuum.pageAddress h 206 == 208 do throw (IO.userError "map stride")

  let stock ← read "size"
  for req in [none, some 512, some 2048] do
    let .error .profile := replay v stock { pageSize? := req } none
      | throw (IO.userError "page-size intent")
  let .error (.input (.header _)) := prepare source limits { pageSize? := some 1000 } none
    | throw (IO.userError "illegal request")
  let .error .profile := replay v stock { opt with reserve? := some 8 } none
    | throw (IO.userError "reserve override")
  let .error .into := replay v stock opt (some "dst") | throw (IO.userError "INTO")
  let .error (.input .profile) := prepare (← read "1024") limits opt none
    | throw (IO.userError "already at requested size")
  for n in ["mapped", "resize-1000", "resize-2048", "resize-full"] do
    let .error .profile := replay v (← read n) opt none | throw (IO.userError n)
  for n in ["resize-edit", "resize-counter"] do
    let .error .transition := replay v (← read n) opt none | throw (IO.userError n)
  let .error (.stopped (.physical (.pointerMap _))) := replay v (← read "resize-parent") opt none
    | throw (IO.userError "wrong parent")
  let .error (.stopped (.physical _)) := replay v (← read "resize-tail") opt none
    | throw (IO.userError "partial target page")
  IO.println "512 → 1024 resize and same-size, intent, framing, parent and preservation controls passed"
