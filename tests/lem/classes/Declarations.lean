module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
meta import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! # Check class and instance jobs in the intact Map import closure -/

open Silmaril.Logic.Lem

private def wanted (d : Surface.Decl) : Bool :=
  d.val matches .classDef .. | .instanceDef ..

private def site (d : Surface.Decl) :=
  (d.span.start.file, d.span.start.offset, d.span.stop.offset,
    (d.val matches .classDef ..), (Reconstruction.Whole.operands d.val).length)

private def check (t : Surface.Target) (ss : Elaboration.Sources) : IO Unit := do
  match Standard.linkSources t ss (profile := Tests.Standard.mathematical t) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    let input := (b.development.order.flatMap (·.decls)).filter wanted
    let jobs := (CrossTarget.Scheduled.sites (CrossTarget.Spine.standard b).development.files).filter fun a =>
      wanted a.decl
    unless jobs.map (fun a => site a.decl) == input.map site do
      throw (IO.userError "class job sites differ from the original declarations in dependency order")
    let rows := jobs.map fun a =>
      let location := s!"{a.decl.span.start.file}:{a.decl.span.start.line}"
      (location, (Classes.Reconstruction.Declarations.scheduled? b a).map fun
        | .inl _ => (1, 0, 0, 0)
        | .inr f =>
          let written := (Reconstruction.Whole.operands a.decl.val).length
          let active := f.profile.cls.methods.length
          (0, 1, active, written - active))
    let mut totals := (0, 0, 0, 0)
    for (location, row) in rows do
      let some (c, i, a, h) := row | throw (IO.userError s!"{repr t} declined {location}")
      let (n, m, x, y) := totals
      totals := (n + c, m + i, x + a, y + h)
    unless totals == (17, 153, 225, 19) do
      throw (IO.userError s!"{repr t} unexpected class, instance and method counts {repr totals}")
    IO.println s!"{repr t} classes, instances, retained methods, omitted methods {repr totals}"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected the pinned Lem library directory")
  let names := ["bool", "basic_classes", "function", "tuple", "maybe", "num", "list", "set_helpers", "set", "map"]
  let ss ← names.mapM fun n => do
    let file := n ++ ".lem"
    return (file, ← IO.FS.readFile (System.FilePath.mk root / file))
  for t in [Surface.Target.hol, .isabelle] do check t ss
