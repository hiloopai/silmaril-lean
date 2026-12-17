module

import ForwardAudit
meta import ForwardAudit

/-! Check Neel Krishnaswami's base-move guard and continuation proof
against the corresponding probe-chain edition. See NOTICES/KrishnaswamiSSA. -/

open Lean ForwardAudit

private def chain := `Silmaril.SSA.KrishnaswamiForwardChain
private def guardRoot := `Silmaril.SSA.KrishnaswamiForwardGuard
private def groups := [(`SSA.V77bedd6d, guardRoot ++ `Thread),
  (`SSA.V4e6bef02, guardRoot ++ `Continuation), (`SSA.V12a1dcfa, chain ++ `Thread),
  (`SSA.Ve0e5f17e, chain ++ `Support), (`SSA.Vc44d1a9d, chain ++ `Phase)]

private def matchers : List Auxiliary := Id.run do
  let owner := `Silmaril.Proofs.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4ChainLem
  let target := Name.num (`_private ++ owner) 0 ++ `SSA.V12a1dcfa.SC.Pool
  return [(`sdDark.reach_sdSys, `sdDark.proof_reach_sdSys), (`dark_cut, `proof_dark_cut)].map
    fun (s, t) => ⟨`PoolLazyS4ChainLem, `SSA.SC.Pool ++ s ++ `match_1_1,
      target ++ t ++ `match_1_1, owner⟩

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for earlier in tables do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let _ :: n :: p :: _ :: _ := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  let final := rows.any fun row => (`SSA.V4e6bef02).isPrefixOf row.2.2.1
  unless rows.size == (if final then 124 else 106) && tables.length == 9 do
    throw <| IO.userError "Incomplete name tables"
  let order := #[guardRoot ++ `Thms, chain ++ `Thms, root ++ `Thms,
    `Silmaril.SSA.KrishnaswamiPEProved.Thms]
  let mods ← match mode with
    | "source" =>
      let first := #[`PoolLazyS4Chain, `PoolLazyFwdStart]
      pure ((if final then first.push `PoolLazyFwdCont else first).map source)
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then sourceInventory env rows matchers
  else
    owners env (← importModules imports {} (level := .exported)) rows matchers groups
    let some p := env.find? `SSA.V77bedd6d.SC.Pool.proof_givenChainOk
      | throw <| IO.userError "Missing chain proof"
    let uses := p.getUsedConstantsAsSet
    unless uses.contains `SSA.V12a1dcfa.SC.Pool.givenChainOk_of &&
        uses.contains `SSA.V2d0080c6.SC.Pool.peOkKn do
      throw <| IO.userError "Wrong partial-equivariance dependency"
    let isolated ← importModules #[{module := guardRoot ++ `Continuation.PoolLazyFwdCont.Thms}] {}
    unless isolated.contains `SSA.V4e6bef02.SC.Pool.fwdMoveContOk &&
        !isolated.contains `SSA.V77bedd6d.SC.Pool.FwdMoveOk &&
        !isolated.contains `SSA.V2d0080c6.SC.Pool.peOkKn do
      throw <| IO.userError "The continuation proof must be independent of PE and the new guard"
  dump env history orig rows matchers
