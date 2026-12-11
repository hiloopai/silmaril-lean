module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Source
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Defs

/-! Export exactly the kernel-checked sources and compare native readbacks. -/

open Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Lists

public def main (args : List String) : IO Unit := do
  match args with
  | ["source", fixture, root] =>
    let sources ← match fixture with
      | "lists" => pure files.val
      | "curry" => pure Curry.files.val
      | _ => throw (IO.userError "unknown example")
    for file in sources do
      IO.FS.writeFile (System.FilePath.mk root / file.filename) file.source
  | [target, mode, path] =>
    let isa := target == "isabelle"
    let swap := mode == "swapped"
    let curry := mode == "curry" || mode == "reversed"
    unless target == profile isa && (mode == "original" || mode == "prefix" || swap || curry) do
      throw (IO.userError "unknown readback profile")
    let text ← IO.FS.readFile path
    if curry then
      -- The full predicate interpretation is noncomputable. Compare exactly
      -- with the fields validated (or rejected) by the kernel in Curry.Source.
      let expected := [Curry.curryFields isa, Curry.curryFields isa (σ := Curry.distinctArgs),
        Curry.testFields isa (mode == "reversed"), Curry.claimFields isa]
      unless text == String.join (expected.map (fun fields => String.intercalate " " fields ++ "\n")) do
        throw (IO.userError "readback differs from the kernel-checked curry fields")
      return
    let [add, first, assertion, ""] := text.splitOn "\n" | throw (IO.userError "wrong result count")
    let (x, y, z) := (add.splitOn " ", first.splitOn " ", assertion.splitOn " ")
    unless x == addFields isa swap && y == firstFields isa && z == claimFields isa do
      throw (IO.userError "readback differs from the kernel-checked fields")
    unless ((added isa).decode (table isa) x).isSome &&
        (check isa (added isa) (retain isa) x).isSome == !swap &&
        (check isa (kept isa) (retain isa) y).isSome &&
        (check isa (claim isa) (select isa) z).isSome do
      throw (IO.userError "unexpected validation result")
  | _ => throw (IO.userError "expected source FIXTURE ROOT or TARGET MODE READBACK")
