module

import Lean
import Lean.Util.FoldConsts

/-! Check unique declaration ownership in the full private import
closure, including Neel Krishnaswami’s total closure inventory and the
released versions of threadwise safety and run effects. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiTotalClosures
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiTotalClosures

-- Lean generates these simplifier theorems on demand in independent
-- proof modules. Check every copy against the kernel environment.
private def generated (c : ConstantInfo) : Bool :=
  match c.name with
  | .str _ "eq_1" | .str _ "congr_simp" => c.isTheorem
  | _ => false

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/total-closures-names.tsv"
  let mut author : NameHashSet := {}
  let mut deps : NameMap Name := {}
  let mut definitions := 0
  for row in rows.toList.drop 1 do
    let [since, mod, kind, src, dst, owner] := row.splitOn "\t"
      | throw <| IO.userError "Expected six columns"
    let area := (mod.drop "SSA.SC.".length).toString
    let first := ["Conc.TotBelow", "Thread.PoolTotBelow"].contains area
    let last := ["Conc.TotBelowRo", "Thread.PoolTotClSeq"].contains area
    unless mod.startsWith "SSA.SC." && (first || last) &&
        since == (if first then "18441d55" else "60339516") do
      throw <| IO.userError s!"Wrong source module or revision for {src}"
    let n := dst.toName
    let target := if src == "SSA.Machine.SafeDTot.validRuns" then "SSA.Machine.SafeDTotRev.validRuns" else src
    unless n.getRoot == `SSA && dst == target && !author.contains n do
      throw <| IO.userError s!"Invalid or repeated mapping for {src}"
    author := author.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing author declaration {n}"
    let part := if kind == "def" then `Defs else `Thms
    let header := api ++ area.toName ++ part
    unless owner.toName == header do throw <| IO.userError s!"Wrong header for {n}"
    deps := deps.insert n header
    if kind == "def" && c.isDefinition then
      definitions := definitions + 1
    else if kind == "theorem" && c.isTheorem then
      let .str parent leaf := n | throw <| IO.userError s!"Invalid name {n}"
      let body := Name.str parent ("proof_" ++ leaf)
      let some proof := env.find? body | throw <| IO.userError s!"Missing proof of {n}"
      unless proof.isTheorem && proof.levelParams == c.levelParams && proof.type == c.type &&
          c.getUsedConstantsAsSet.contains body do
        throw <| IO.userError s!"Proof reference or signature changed at {n}"
      deps := deps.insert body (impl ++ area.toName)
    else
      throw <| IO.userError s!"Wrong kind for {n}"
  unless author.size == 40 && definitions == 6 do
    throw <| IO.userError "Incomplete author inventory"
  let source := #[
    (`SSA.Machine.SafeDTotRev, `Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Defs),
    (`SSA.Machine.SafeDTFRev, `Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Defs),
    (`SSA.Pool.LeRet, `Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Defs),
    (`SSA.Designated.Ref.scTot, `Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Defs),
    (`SSA.V4b3f8f5b.SC.CEffRegR, `Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Defs)]
  let mut expected : NameMap Name := {}
  let mut aux : NameHashSet := {}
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
      if impl.isPrefixOf m.module && generated c then
        aux := aux.insert c.name
        continue
      if expected.contains c.name then throw <| IO.userError s!"Duplicate local name {c.name}"
      expected := expected.insert c.name m.module
  for (n, owner) in deps.toList do
    unless expected.find? n == some owner do
      throw <| IO.userError s!"Expected {n} in {owner}"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if aux.contains c.name then
        let some orig := env.find? c.name | throw <| IO.userError s!"Missing {c.name}"
        unless orig.isTheorem && c.isTheorem && c.type == orig.type &&
            c.value? true == orig.value? true do
          throw <| IO.userError s!"Inconsistent generated lemma {c.name} in {m.module}"
      let some target := expected.find? c.name | continue
      let some idx := env.getModuleIdxFor? c.name | throw <| IO.userError s!"Missing {c.name}"
      unless m.module == target && env.header.moduleNames[idx.toNat]! == target && !seen.contains c.name do
        throw <| IO.userError s!"Conflicting owner of {c.name}, expected {target}"
      seen := seen.insert c.name
  for (n, _) in source do
    unless seen.contains n do throw <| IO.userError s!"Missing original declaration {n}"
  IO.println s!"Verified {author.size} author names, {definitions} definitions and {author.size - definitions} proof references."
  IO.println s!"Verified {seen.size} unique owners, including {source.size} original declarations."
  IO.println s!"Verified identical types and proofs for {aux.size} generated simplifier lemmas."
