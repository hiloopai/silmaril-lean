module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source

/-! Export exactly the kernel-checked sources and compare native readbacks. -/

open Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

public def main (args : List String) : IO Unit := do
  match args with
  | ["source", root] =>
    for file in files.val do
      IO.FS.writeFile (System.FilePath.mk root / file.filename) file.source
  | [target, mode, path] =>
    let isa := target == "isabelle"
    let swap := mode == "swapped"
    unless target == profile isa && (mode == "original" || mode == "prefix" || swap) do
      throw (IO.userError "unknown readback profile")
    let text ← IO.FS.readFile path
    let [add, first, assertion, ""] := text.splitOn "\n" | throw (IO.userError "wrong result count")
    let (x, y, z) := (add.splitOn " ", first.splitOn " ", assertion.splitOn " ")
    unless x == addFields isa swap && y == firstFields isa && z == claimFields isa do
      throw (IO.userError "readback differs from the kernel-checked fields")
    unless ((added isa).decode (table isa) x).isSome &&
        (check isa (added isa) (retain isa) x).isSome == !swap &&
        (check isa (kept isa) (retain isa) y).isSome &&
        (check isa (claim isa) (select isa) z).isSome do
      throw (IO.userError "unexpected validation result")
  | _ => throw (IO.userError "expected source ROOT or TARGET MODE READBACK")
