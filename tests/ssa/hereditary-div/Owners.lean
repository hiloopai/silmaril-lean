module

import Lean
import Lean.Util.FoldConsts

/-! Verify the declaration index for Neel Krishnaswami's two additions at
`0a48f25b`. Follow types and private proof bodies to check ownership and
independence from the concurrent derivation rules. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiHereditaryDiv
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiHereditaryDiv

private def lookup (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  return c

-- Imported modules can independently generate the same congruence or
-- equation lemma. Check each such copy against the selected kernel owner.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ "congr_simp" | .str _ "eq_1" | .str _ "eq_2" | .str _ "hcongr_6" => true
  | _ => false

private def inventory (env : Environment) : IO (NameMap Name) := do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/hereditary-div-names.tsv"
  let mut expected : NameMap Name := {}
  let mut defs := 0
  let mut thms := 0
  for row in rows.toList.drop 1 do
    let [mod, kind, source, owner] := row.splitOn "\t"
      | throw <| IO.userError "Expected four columns"
    let (area, ns) ← match mod with
      | "SSA.SC.Thread.PoolTotClDiv" => pure (`Thread.PoolTotClDiv, `SSA.SC.Pool)
      | "SSA.SC.Conc.TotClRo" => pure (`Conc.TotClRo, `SSA.Ref)
      | _ => throw <| IO.userError s!"Unexpected author module {mod}"
    let n := source.toName
    let header := api ++ area ++ (if kind == "def" then `Defs else `Thms)
    unless ns.isPrefixOf n && owner.toName == header && !expected.contains n do
      throw <| IO.userError s!"Invalid or repeated mapping for {n}"
    expected := expected.insert n header
    let c ← lookup env n
    if kind == "def" && c.isDefinition then
      defs := defs + 1
    else if kind == "theorem" && c.isTheorem then
      let .str parent leaf := n | throw <| IO.userError s!"Invalid name {n}"
      let body := Name.str parent ("proof_" ++ leaf)
      let proof ← lookup env body
      let some v := c.value? true | throw <| IO.userError s!"Missing wrapper for {n}"
      unless proof.isTheorem && proof.levelParams == c.levelParams && proof.type == c.type &&
          v.eta.isConstOf body do
        throw <| IO.userError s!"Wrong proof or signature for {n}"
      expected := expected.insert body (impl ++ area)
      thms := thms + 1
    else
      throw <| IO.userError s!"Wrong declaration kind for {n}"
  unless defs == 3 && thms == 16 do throw <| IO.userError "Incomplete author inventory"
  return expected

private def uses (env : Environment) (roots : Array Name) : IO NameHashSet := do
  let mut seen : NameHashSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n.getRoot == `SSA && ["CDer", "CEq", "CRule", "CStep", "eqEffect"].any
        (fun part => n.toString.contains ("." ++ part)) then
      throw <| IO.userError s!"Unexpected dependence on the concurrent calculus at {n}"
    for dep in (← lookup env n).getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  return seen

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let localNames ← inventory env
  let reached ← uses env (localNames.toList.map Prod.fst).toArray
  let mut expected := localNames
  for (n, owner) in #[
      (`SSA.Machine.SafeDTFRev, `Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Defs),
      (`SSA.SC.Pool.TotClO, `Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs),
      (`SSA.SC.Pool.DivAt.more, `Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTripleRuns.Thms),
      (`SSA.Ref.scTotCl_roInv_of_ends, `Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms),
      (`SSA.V4b3f8f5b.SC.CEffRegR, `Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Defs),
      (`SSA.NoLockset, `Silmaril.SSA.KrishnaswamiStageOps.Thread.Obs.Defs),
      (`SSA.Pool.RoR, `Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs)] do
    unless reached.contains n do throw <| IO.userError s!"Missing dependency {n}"
    expected := expected.insert n owner
  let mut seen : NameHashSet := {}
  let mut copies : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let localModule := api.isPrefixOf m.module || impl.isPrefixOf m.module
    for c in data.constants do
      let n := c.name
      if localModule && !localNames.contains n then
        throw <| IO.userError s!"Unlisted local declaration {n}"
      unless reached.contains n do continue
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {n}"
      let owner := env.header.moduleNames[idx.toNat]!
      if m.module != owner && !expected.contains n && generated n then
        let orig ← lookup env n
        unless c.isTheorem && orig.isTheorem && c.levelParams == orig.levelParams &&
            c.type == orig.type && c.value? true == orig.value? true do
          throw <| IO.userError s!"Inconsistent generated lemma {n} in {m.module}"
        copies := copies.insert n
        continue
      unless m.module == owner && (expected.find? n).getD owner == owner && !seen.contains n do
        throw <| IO.userError s!"Conflicting owner of {n} in {m.module}"
      seen := seen.insert n
  unless seen.size == reached.size do throw <| IO.userError "Missing private dependency data"
  IO.println s!"Verified 19 author declarations and 16 proof references."
  IO.println s!"{seen.size - copies.size} unique owners and {copies.size} identical generated lemmas."
