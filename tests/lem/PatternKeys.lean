module

import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
meta import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
meta import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

/-! # Compare the original tuple grouping probes with the pinned Lem checker -/

open Silmaril.Logic.Lem.Pattern.Linker.Keys Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

public def main : List String → IO Unit
  | ["--client"] => IO.println (values ++ "\n" ++ accepted)
  | ["--conflicts", dir] => do
    for (src, i) in conflicts.zipIdx do
      IO.FS.writeFile (System.FilePath.mk dir / s!"conflictKeys{i}.lem") (values ++ "\n" ++ src)
  | ["--inferred", dir] => do
    unless Results.Tests.Imports.passes do throw (IO.userError "an inferred export probe disagreed")
    let path := System.FilePath.mk dir
    IO.FS.writeFile (path / "start.lem") Results.Tests.Imports.producer
    IO.FS.writeFile (path / "bridge.lem") Results.Tests.Imports.bridge
    IO.FS.writeFile (path / "use.lem") Results.Tests.Imports.accepted
    for ((_, bad), i) in Results.Tests.Imports.probes.zipIdx do
      IO.FS.writeFile (path / s!"conflict{i}.lem") (Results.Tests.Imports.client [bad])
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
  | _ => throw (IO.userError "expected a library directory, --client, --inferred DIRECTORY, --results DIRECTORY or --conflicts DIRECTORY")
