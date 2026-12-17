module

import Lean

/-! Check the owners of Neel Krishnaswami's thirteen §10.7 theorems.
Use `ClosureAudit.lean` separately for the transitive axiom and import checks. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiTotalRoutine

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/total-routine-names.tsv"
  let mut expected : Std.HashMap Name Name := {}
  for row in rows.toList.drop 1 do
    let ["1d6c8bd4", source, "theorem", before, after, owner] := row.splitOn "\t"
      | throw <| IO.userError s!"Malformed row: {row}"
    let n := after.toName
    unless before == after && !expected.contains n &&
        (`SSA.SC).isPrefixOf source.toName &&
        owner.toName == (source.toName.replacePrefix `SSA.SC api) ++ `Thms do
      throw <| IO.userError s!"Invalid mapping for {before}"
    expected := expected.insert n owner.toName
  unless expected.size == 13 do throw <| IO.userError "Expected thirteen author declarations"
  let mut seen : NameHashSet := {}
  -- Inspect each module, since a lookup by name alone cannot detect a second owner.
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && c.isTheorem && !seen.contains c.name do
          throw <| IO.userError s!"Incorrect or duplicate owner for {c.name} in {m.module}"
        seen := seen.insert c.name
      else if api.isPrefixOf m.module && !c.name.isInternal then
        throw <| IO.userError s!"Unlisted declaration {c.name}"
  unless seen.size == expected.size do throw <| IO.userError "Incomplete author API"
  IO.println s!"Verified {seen.size} unique theorem owners."
