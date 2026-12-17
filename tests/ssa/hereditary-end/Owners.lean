module

import Lean

/-! Check unique declaration ownership in the full private import
closure, including Neel Krishnaswami’s hereditary end theorem inventory
and the released versions of total safety and the scheduler bridges. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiHereditaryEnd
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/hereditary-end-names.tsv"
  let mut author : NameHashSet := {}
  let mut deps : NameMap Name := {}
  let mut privateCount := 0
  let mut definitions := 0
  let mut structures := 0
  for row in rows.toList.drop 1 do
    let [mod, kind, src, owner] := row.splitOn "\t"
      | throw <| IO.userError "Expected four columns"
    let area := (mod.drop "SSA.SC.".length).toString
    unless mod.startsWith "SSA.SC." &&
        ["Conc.TotClEnd", "Std.TotClEnd", "Thread.PoolTotClInv", "Thread.PoolTotClEnd",
         "Thread.PoolTotClDead", "Thread.PoolTripleRuns", "Thread.PoolSoundAll"].contains area do
      throw <| IO.userError s!"Wrong source module for {src}"
    let header := if kind == "private theorem" then impl ++ area.toName
      else api ++ area.toName ++ (if kind == "theorem" then `Thms else `Defs)
    unless owner.toName == header do throw <| IO.userError s!"Wrong header for {src}"
    let n := if kind == "private theorem" then
      (.num (`_private ++ header) 0) ++ src.toName else src.toName
    unless src.toName.getRoot == `SSA && !author.contains n do
      throw <| IO.userError s!"Invalid or repeated mapping for {src}"
    author := author.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing author declaration {n}"
    deps := deps.insert n header
    if kind == "def" && c.isDefinition then
      definitions := definitions + 1
    else if kind == "structure" && isStructure env n then
      structures := structures + 1
    else if kind == "private theorem" && c.isTheorem then
      privateCount := privateCount + 1
    else if kind == "theorem" && c.isTheorem then
      let .str parent leaf := n | throw <| IO.userError s!"Invalid name {n}"
      let body := Name.str parent ("proof_" ++ leaf)
      let some proof := env.find? body | throw <| IO.userError s!"Missing proof of {n}"
      let some wrapper := c.value? true | throw <| IO.userError s!"Missing wrapper {n}"
      unless proof.isTheorem && proof.levelParams == c.levelParams && proof.type == c.type &&
          wrapper.eta.isConstOf body do
        throw <| IO.userError s!"Proof reference or signature changed at {n}"
      deps := deps.insert body (impl ++ area.toName)
    else
      throw <| IO.userError s!"Wrong kind for {n}"
  unless author.size == 35 && definitions == 2 && structures == 2 && privateCount == 2 do
    throw <| IO.userError "Incomplete author inventory"
  let source := #[
    (`SSA.Machine.SafeDTFRev, `Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Defs),
    (`SSA.Pool.ValidRuns, `Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Defs),
    (`SSA.SC.Pool.TotClO, `Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs),
    (`SSA.SC.Pool.TotCl, `Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs),
    (`SSA.Ref.scTotCl, `Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Defs),
    (`SSA.SC.Pool.TotCl.conseq, `Silmaril.SSA.KrishnaswamiHereditaryLaws.Thread.PoolTotClLaws.Thms),
    (`SSA.Designated.Ref.exitPostT, `Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Defs),
    (`SSA.SC.Pool.exitsTo_closed_iff_ends_runs, `Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6.Thms),
    (`SSA.SC.Pool.diverges_closed_iff_divAt_runs, `Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6.Thms),
    (`SSA.SC.Pool.blocked_closed_iff_stuckAt_runs, `Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms)]
  let mut expected : NameMap Name := {}
  for (n, m) in source do expected := expected.insert n m
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || impl.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!impl.isPrefixOf dep.module || (dep.isExported && api.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    for c in data.constants do
      if expected.contains c.name then throw <| IO.userError s!"Duplicate local name {c.name}"
      expected := expected.insert c.name m.module
  for (n, owner) in deps.toList do
    unless expected.find? n == some owner do
      throw <| IO.userError s!"Expected {n} in {owner}"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let some target := expected.find? c.name | continue
      let some idx := env.getModuleIdxFor? c.name | throw <| IO.userError s!"Missing {c.name}"
      unless m.module == target && env.header.moduleNames[idx.toNat]! == target && !seen.contains c.name do
        throw <| IO.userError s!"Conflicting owner of {c.name}, expected {target}"
      seen := seen.insert c.name
  for (n, _) in source do
    unless seen.contains n do throw <| IO.userError s!"Missing original declaration {n}"
  unless seen.size == 83 + source.size do
    throw <| IO.userError "Unexpected number of local declarations"
  IO.println s!"Verified {author.size} author names, including {privateCount} private helpers and 29 proof references."
  IO.println s!"Verified {seen.size} unique owners, including {source.size} original declarations."
