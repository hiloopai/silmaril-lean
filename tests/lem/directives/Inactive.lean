module

import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! Check original selections without evaluating mathematical primitive values. -/

open Silmaril.Logic.Lem Elaboration CrossTarget

private def checked {α : Type} (r : Check α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (toString e))

private def inspect {ss t} (d : Spine t ss) : IO Unit := do
  for (path, decl) in declarations d.source.inputs do
    let .value (.inline ts b) := decl.val | continue
    if selected t ts then continue
    match Directives.Inactive.checkInline d path decl.span ts b with
    | .ok a =>
      let k := ".".intercalate (path ++ [a.primary])
      IO.println s!"{targetName t}\t{k}\t{decl.span.start.line}\t{a.req.2.needs.length}"
    | .error e => throw (IO.userError (toString e))

private def run (ss : Sources) (probe : Bool) : IO Unit := do
  match Standard.linkSources .hol ss (profile := Tests.Standard.mathematical .hol),
      Standard.linkSources .isabelle ss (profile := Tests.Standard.mathematical .isabelle) with
  | .ok h, .ok i =>
    let a := Spine.standard h
    let b := Spine.standard i
    if probe then
      let pass := (Directives.Inactive.checkInlines a).isOk
      unless pass == (Directives.Inactive.checkInlines b).isOk && pass == (a.checkStrict b).isOk do
        throw (IO.userError "different single and joint results")
      IO.println pass
    else
      inspect a
      inspect b
      let _ ← checked (a.checkStrict b)
  | .error e, _ | _, .error e => throw (IO.userError (toString e))

public def main (args : List String) : IO Unit := do
  let root :: files := args | throw (IO.userError "expected a source directory and filenames")
  if files.isEmpty then throw (IO.userError "empty batch")
  let ss : Sources ← files.mapM fun (f : String) => do
    return (f, ← IO.FS.readFile (System.FilePath.mk root / f))
  if files.all (·.startsWith "probe") then
    for p in ss do run [p] true
  else run ss false
