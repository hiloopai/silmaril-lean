module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
meta import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs

/-! Replay ocamlyacc reductions against the original Surface.File. -/
open Silmaril.Logic.Lem.Surface Parser.Certificate

public def main (paths : List String) : IO Unit := do
  for path in paths do
    let source ← IO.FS.readFile path
    let text ← IO.FS.readFile (path ++ ".steps")
    let some steps := (text.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"invalid reduction trace for {path}")
    let some w := decode steps
      | throw (IO.userError s!"unbalanced reduction trace for {path}")
    unless (parse path source w).isSome do
      throw (IO.userError s!"certificate does not reconstruct the located file {path}")
