module

import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare
meta import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum.Clustered

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected scratch folder")
  let dir := System.FilePath.mk folder
  let source : Bytes := ⟨← IO.FS.readBinFile (dir / "source")⟩
  let c ← IO.ofExcept ((prepare source limits none).mapError reprStr)
  let a := c.checked.after.binding.tree.assembly
  let interiors := a.tree.pagesEvidence.filter (·.kind.isInterior)
  unless a.entries.length == 480 && (interiors.map (·.cells.length)).sum == 23 do
    throw (IO.userError "unexpected primary records")
  IO.FS.writeBinFile (dir / "native") c.bytes.data

  -- Page 4 belongs to page 28. Substitute the tree root for the immediate parent.
  let wrong : Bytes := ⟨c.bytes.data.set! 521 3⟩
  let .error (.stopped (.physical (.pointerMap _))) := replay c.before wrong none
    | throw (IO.userError "wrong leaf parent")
  IO.FS.writeBinFile (dir / "parent") wrong.data
  let .error (.input .into) := prepare source limits (some "dst") | throw (IO.userError "INTO")
  let .error (.input .profile) := prepare c.bytes limits none | throw (IO.userError "mapped source")
  -- Removing every other key leaves three source levels. Repacking needs only two.
  let thin : Bytes := ⟨← IO.FS.readBinFile (dir / "thin")⟩
  let .error (.output .profile) := prepare thin limits none | throw (IO.userError "height change")
  IO.println "clustered candidate, parent-link and profile controls passed"
