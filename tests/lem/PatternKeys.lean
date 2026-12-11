module

import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
meta import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
meta import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

/-! # Compare the original tuple grouping probes with the pinned Lem checker -/

open Silmaril.Logic.Lem.Pattern.Linker.Keys Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

private def paired (dir : String) (ok : Bool) (producer bridge : String)
    (probes : List (String × String)) : IO Unit := do
  unless ok do throw (IO.userError "an imported pattern probe disagreed")
  let path := System.FilePath.mk dir
  IO.FS.writeFile (path / "start.lem") producer
  IO.FS.writeFile (path / "bridge.lem") bridge
  IO.FS.writeFile (path / "use.lem") (Results.Tests.Imports.client (probes.map Prod.fst))
  for ((_, bad), i) in probes.zipIdx do
    IO.FS.writeFile (path / s!"conflict{i}.lem") (Results.Tests.Imports.client [bad])

public def main : List String → IO Unit
  | ["--client"] => IO.println (values ++ "\n" ++ accepted)
  | ["--lexical", dir] => do
    paired dir Results.Tests.Lexical.passes
      Results.Tests.Lexical.producer Results.Tests.Lexical.bridge Results.Tests.Lexical.probes
    let path := System.FilePath.mk dir
    for (text, i) in Results.Tests.Lexical.conflicting.zipIdx do
      IO.FS.writeFile (path / s!"conflictUse{i}.lem") ("open import Start\n" ++ text)
    IO.FS.writeFile (path / "pick.lem") Results.Tests.Lexical.pick
    IO.FS.writeFile (path / "mixed.lem") Results.Tests.Lexical.mixed
  | "--lexical" :: _ => throw (IO.userError "expected --lexical DIRECTORY")
  | ["--conflicts", dir] => do
    for (src, i) in conflicts.zipIdx do
      IO.FS.writeFile (System.FilePath.mk dir / s!"conflictKeys{i}.lem") (values ++ "\n" ++ src)
  | ["--inferred", dir] => paired dir Results.Tests.Imports.passes
      Results.Tests.Imports.producer Results.Tests.Imports.bridge Results.Tests.Imports.probes
  | ["--indexed", dir] => do
    paired dir Results.Tests.Indexed.passes
      Results.Tests.Indexed.producer Results.Tests.Indexed.bridge Results.Tests.Indexed.probes
    IO.FS.writeFile (System.FilePath.mk dir / "swapped.lem") Results.Tests.Indexed.swapped
  | ["--members", dir] => do
    paired dir Results.Tests.Members.passes
      Results.Tests.Members.producer Results.Tests.Members.bridge Results.Tests.Members.probes
    for (text, i) in Results.Tests.Members.unused.zipIdx do
      IO.FS.writeFile (System.FilePath.mk dir / s!"conflictUnused{i}.lem") text
    IO.println s!"Both targets rejected {Results.Tests.Members.unused.length} unused datatype values."
  | ["--results", dir] => do
    unless Results.Tests.passes do throw (IO.userError "an imported pattern result probe disagreed")
    let path := System.FilePath.mk dir
    IO.FS.writeFile (path / "defs.lem") Results.Tests.library
    IO.FS.writeFile (path / "use.lem") Results.Tests.accepted
    IO.FS.writeFile (path / "vectors.lem") Results.Tests.vectorClient
    let errors := Results.Tests.conflicts ++ Results.Tests.vectorConflicts
    for (text, i) in errors.zipIdx do
      IO.FS.writeFile (path / s!"conflict{i}.lem") (Results.Tests.client text)
    IO.println s!"Both targets checked {Results.Tests.observations.length} imported results, \
      {Results.Tests.vectors.length} vector results and rejected {errors.length} grouping conflicts."
  | [_] => do
    unless passes do throw (IO.userError "a grouped pattern probe disagreed")
    IO.println s!"Both standard targets checked ten signed observations and rejected {conflicts.length} conflicts."
  | _ => throw (IO.userError "expected a library directory, --client, --inferred DIRECTORY, --indexed DIRECTORY, --members DIRECTORY, --results DIRECTORY or --conflicts DIRECTORY")
