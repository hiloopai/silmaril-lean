module

import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare
meta import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum.Clustered

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩

public def main (args : List String) : IO Unit := do
  let folder :: sizes := args | throw (IO.userError "expected scratch folder")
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
  let .error (.input (.stopped (.physical (.tree 2 (.limit (.depth _)))))) :=
      prepareWith .validated source { limits with maxDepth := 2 } none
    | throw (IO.userError "depth limit")
  let .error (.input .into) := prepareWith .validated thin limits (some "dst")
    | throw (IO.userError "validated INTO")
  let flex ← IO.ofExcept ((prepareWith .validated source limits none).mapError reprStr)
  unless flex.bytes == c.bytes do throw (IO.userError "height policy changed allocation")
  for name in ["thin", "one"] do
    let src : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    let result ← IO.ofExcept ((prepareWith .validated src limits none).mapError reprStr)
    IO.FS.writeBinFile (dir / (name ++ "-native")) result.bytes.data
  let same ← IO.ofExcept ((prepareSized .source source limits none).mapError reprStr)
  unless same.bytes == c.bytes do throw (IO.userError "source size changed 512-byte output")
  for name in sizes do
    let src : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    let .error (.input .profile) := prepareWith .validated src limits none
      | throw (IO.userError "widened 512-byte builder")
    let result ← IO.ofExcept ((prepareSized .source src limits none).mapError reprStr)
    IO.FS.writeBinFile (dir / (name ++ "-native")) result.bytes.data
  for name in ["altroot", "altkey", "reserve"] do
    let src : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    let .error (.input .profile) := prepareSized .source src limits none
      | throw (IO.userError name)
  for name in ["1024", "altroot", "altkey"] do
    let src : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
    let policy := if name == "altkey" then CatalogRule.twoToOne else CatalogRule.keep
    let result ← IO.ofExcept ((prepareCatalog policy .source src limits none).mapError reprStr)
    let dest := dir / (name ++ "-native")
    if name == "1024" then
      unless result.bytes.data == (← IO.FS.readBinFile dest) do throw (IO.userError "changed allocation")
    else
      IO.FS.writeBinFile dest result.bytes.data
    let other := if name == "altkey" then CatalogRule.keep else CatalogRule.twoToOne
    let .error (.input .profile) := prepareCatalog other .source src limits none
      | throw (IO.userError "wrong catalog policy")
  let broken : Bytes := ⟨← IO.FS.readBinFile (dir / "redirected")⟩
  let .error (.input (.stopped (.physical (.ownership _)))) := prepareCatalog .keep .source broken limits none
    | throw (IO.userError "unowned pages after root redirection")
  IO.println "clustered candidate, parent-link and profile controls passed"
