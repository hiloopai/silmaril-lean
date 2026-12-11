module

import Silmaril.Formats.Sqlite.Vacuum.Detached.Defs
import Silmaril.Formats.Sqlite.Vacuum.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.Detached.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum.Detached

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩
private def req : Request := ⟨some "destination", .incremental, { pageSize? := some 1024 }⟩

public def main (args : List String) : IO Unit := do
  let [folder, stage] := args | throw (IO.userError "expected folder and stage")
  let dir := System.FilePath.mk folder
  let read := fun (name : String) => Bytes.mk <$> IO.FS.readBinFile (dir / name)
  let source ← read "source"
  if stage == "prepare" then
    let c ← IO.ofExcept ((prepare source limits req).mapError reprStr)
    IO.FS.writeBinFile (dir / "into-native") c.bytes.data
    return
  let v ← IO.ofExcept ((Vacuum.Clustered.verify source limits).mapError reprStr)
  let legacy ← IO.ofExcept ((Vacuum.compactInto source req.options).mapError reprStr)
  let .error .profile := replay v legacy.bytes req | throw (IO.userError "unmapped compactInto")
  for name in ["into-stock", "into-native"] do
    let b ← read name
    let r ← IO.ofExcept ((replay v b req).mapError reprStr)
    let a := r.after.binding.tree.assembly
    let inner := a.tree.pagesEvidence.filter (·.kind.isInterior)
    unless a.entries.length == 480 && (inner.map (·.cells.length)).sum == 11 do
      throw (IO.userError "interior records")
    let .error .transition := Vacuum.Resize.replay v b req.options none
      | throw (IO.userError "destination counter used in place")
    let .error .into := Vacuum.Resize.replay v b req.options req.into?
      | throw (IO.userError "in-place intent")
  for name in ["size", "resize-native", "into-edit", "into-version"] do
    let .error .transition := replay v (← read name) req | throw (IO.userError name)
  let early ← IO.ofExcept ((prepare (← read "into-early") limits req).mapError reprStr)
  unless early.bytes == (← read "into-native") do throw (IO.userError "destination writer version")
  let stock ← read "into-stock"
  let .error .into := replay v stock { req with into? := none } | throw (IO.userError "missing INTO")
  let .error (.input .profile) := prepare source limits { req with mode := .off }
    | throw (IO.userError "mode")
  let .error .profile := replay v stock { req with options := {} } | throw (IO.userError "size")
  let .error (.stopped (.physical (.pointerMap _))) := replay v (← read "into-parent") req
    | throw (IO.userError "wrong parent")
  IO.println "detached replay, counter, payload, parent and request controls passed"
