module

import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
meta import Silmaril.Logic.Lem.Surface.Defs

/-! Extract requests and ordered direct premises from the complete parsed file. -/

open Silmaril.Logic.Lem Indreln.Source

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the original caml_typedef.lem")
  let f ← IO.ofExcept (Surface.parseFileNamed path (← IO.FS.readFile path))
  let mut earlier := []
  for d in f.decls do
    if let .relations .all rs rules := d.val then
      let here := earlier ++ rs
      for r in rs do
        let wit := (r.witness.map (·.val)).getD "-"
        let chk := (r.check.map (·.val)).getD "-"
        IO.println s!"member {d.span.start.line} {r.name.val} {wit} {chk} {r.functions.length}"
      for r in rules do
        let goals ← IO.ofExcept (Adapter.subgoals (memberNames here) 256 r.premise)
        let names := String.intercalate " " (goals.map fun g => memberNames here g.1)
        IO.println s!"rule {r.name.val} {r.relation.val} {r.binders.length} {names}"
      earlier := here
    else if d.val matches .relations .. | .moduleDef .. then
      throw (IO.userError "unexpected target or nested module")
