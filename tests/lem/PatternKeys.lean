module

import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
meta import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

/-! # Compare the original tuple grouping probes with the pinned Lem checker -/

open Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests

public def main : List String → IO Unit
  | ["--client"] => IO.println (values ++ "\n" ++ accepted)
  | ["--conflicts", dir] => do
    for (src, i) in conflicts.zipIdx do
      IO.FS.writeFile (System.FilePath.mk dir / s!"conflictKeys{i}.lem") (values ++ "\n" ++ src)
  | [_] => do
    unless passes do throw (IO.userError "a grouped pattern probe disagreed")
    IO.println s!"Both standard targets checked seven signed observations and rejected {conflicts.length} conflicts."
  | _ => throw (IO.userError "expected a library directory, --client or --conflicts DIRECTORY")
