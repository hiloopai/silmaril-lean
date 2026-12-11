module

import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
meta import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! Check original selections without evaluating mathematical primitive values. -/

open Silmaril.Logic.Lem Elaboration CrossTarget

private def checked {α : Type} (r : Check α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (toString e))

open Directives.Inactive

private def inspect {ss t} (d : Spine t ss) : IO Unit := do
  for (path, decl) in declarations d.source.inputs do
    let .value (.inline ts b) := decl.val | continue
    if selected t ts then continue
    match Directives.Inactive.checkInline d path decl.span ts b with
    | .ok a =>
      let k := ".".intercalate (path ++ [a.primary])
      IO.println s!"{targetName t}\t{k}\t{decl.span.start.line}\t{a.req.2.needs.length}"
    | .error e => throw (IO.userError (toString e))

private def refuted {ss t path l dst kind id xs rhs} {d : Spine t ss}
    (a : Replacement.Body d path l dst kind id xs rhs) : Bool :=
  match dst, kind, a with
  | .coq, .function, b => (Replacement.Word.refute? b).isSome
  | _, _, _ => false

private def replacements {ss t} (d : Spine t ss) : IO Unit := do
  for (path, decl) in declarations d.source.inputs do
    let some u := Replacement.input? decl.val | continue
    if t == u.dst || Replacement.quoted u.rhs then continue
    match Replacement.check d path decl.span u.dst u.kind u.id u.xs u.rhs with
    | .error e => throw (IO.userError (toString e))
    | .ok a =>
      let k := ".".intercalate a.key
      let label ← if path == ["Word"] then do
          unless refuted a do throw (IO.userError s!"missing projection refutation at {k}")
          pure "refuted"
        else if a.key == ["Relation", "relFromSet"] then do
          unless a.agreement?.isSome do throw (IO.userError s!"missing saved-body agreement at {k}")
          pure "proved"
        else if a.key == ["Basic_classes", "defaultCompare"] then do
          unless (a.site.scope.visible.unavailableAt a.key).isSome && (d.world.lookup a.key).isNone do
            throw (IO.userError s!"expected an unavailable subject at {k}")
          pure "unavailable"
        else pure "typed"
      IO.println s!"{targetName t}\t{k}\t{decl.span.start.line}\t{a.req.2.needs.length}\t{label}"

private def single {ss t} (d : Spine t ss) : Bool :=
  (checkInlines d).isOk && (Replacement.checkReplacements d).isOk

private def run (ss : Sources) (probe : Bool) : IO Unit := do
  match Standard.linkSources .hol ss (profile := Tests.Standard.mathematical .hol),
      Standard.linkSources .isabelle ss (profile := Tests.Standard.mathematical .isabelle) with
  | .ok h, .ok i =>
    let a := Spine.standard h
    let b := Spine.standard i
    if probe then
      let pass := single a
      unless pass == single b && pass == (a.checkStrict b).isOk do
        throw (IO.userError "different single and joint results")
      IO.println pass
    else
      inspect a
      inspect b
      replacements a
      replacements b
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
