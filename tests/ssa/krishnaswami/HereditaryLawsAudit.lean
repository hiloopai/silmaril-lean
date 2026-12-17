module

import Lean

/-! Silmaril audit of the new public names in Neel Krishnaswami's
`lean/SSA/SC.lean` at `591017e0`. Run ClosureAudit for proof dependencies. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiHereditaryLaws

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/hereditary-laws-names.tsv"
  let mut expected : Std.HashMap Name (Name × Bool) := {}
  let mut count := 0
  for row in rows.toList.drop 1 do
    let ["591017e0", src, kind, before, after, owner] := row.splitOn "\t"
      | throw <| IO.userError s!"Malformed mapping {row}"
    let name := after.toName
    let thm := kind == "theorem"
    unless (thm || kind == "def") && before == after && !expected.contains name &&
        (`SSA.SC).isPrefixOf src.toName &&
        owner.toName == src.toName.replacePrefix `SSA.SC api ++ (if thm then `Thms else `Defs) do
      throw <| IO.userError s!"Invalid mapping for {name}"
    if thm then count := count + 1
    expected := expected.insert name (owner.toName, thm)
  unless expected.size == 34 && count == 31 do
    throw <| IO.userError "Expected 31 theorems and 3 definitions"
  let mut seen : NameHashSet := {}
  let mut helpers := 0
  -- Inspect every module's actual entries. Name lookup alone can hide a second owner.
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some (owner, thm) := expected[c.name]? then
        unless m.module == owner && (if thm then c.isTheorem else c.isDefinition) &&
            env.getModuleIdxFor? c.name == env.getModuleIdx? owner && !seen.contains c.name do
          throw <| IO.userError s!"Unexpected or duplicate owner of {c.name} in {m.module}"
        seen := seen.insert c.name
      else if [`SSA.Ref.scTotClSafety.match_1, `SSA.Ref.scRunsTotClSafety.match_1].contains c.name then
        unless c.isDefinition && m.module == api ++ `Conc.TotClSafety.Defs do
          throw <| IO.userError s!"Unexpected matcher {c.name}"
      else if api.isPrefixOf m.module && !c.name.isInternal then
        throw <| IO.userError s!"Unlisted public declaration {c.name}"
      if privateToUserName c.name == `SSA.Designated.Ref.HereditaryProofs.supports_actPostCl then
        unless m.module == `Silmaril.Proofs.SSA.KrishnaswamiHereditaryLaws.Conc.TotClLaws &&
            isPrivateName c.name && c.isTheorem do
          throw <| IO.userError "Expected a private proof of action-post support"
        helpers := helpers + 1
  unless seen.size == expected.size && helpers == 1 do
    throw <| IO.userError "Incomplete hereditary-law port"
  IO.println s!"Verified {seen.size} unique public owners and one private source helper."
