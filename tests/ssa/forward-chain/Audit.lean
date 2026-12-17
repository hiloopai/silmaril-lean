module

import ForwardAudit
meta import ForwardAudit

/-! Verify five SC modules at each of Neel Krishnaswami's three probe-chain
pins. The first two proof matchers moved into the hidden implementation.
See NOTICES/KrishnaswamiSSA. -/

open Lean ForwardAudit

private def chain := `Silmaril.SSA.KrishnaswamiForwardChain
private def groups := [(`SSA.V12a1dcfa, chain ++ `Thread),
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
  let has := fun (ns : Name) => rows.any fun row => ns.isPrefixOf row.2.2.1
  let count := if has `SSA.Vc44d1a9d then 105 else if has `SSA.Ve0e5f17e then 104 else 103
  unless rows.size == count && tables.length == 8 do throw <| IO.userError "Incomplete name tables"
  let order := #[chain ++ `Support.PoolLazyS4.Thms, chain ++ `Phase.PoolLazyS4.Thms,
    chain ++ `Thms, root ++ `Thms, `Silmaril.SSA.KrishnaswamiPEKnown.Thms]
  let mods ← match mode with
    | "source" => pure (#[`PoolLazyS4Chain, `PoolLazyFwdStart].map source)
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then sourceInventory env rows matchers
  else
    let ns := `SSA.Vc44d1a9d.SC.Pool.Comparison
    let additions := #[`supportedState, `widenKnown, `allNames_iff].map fun k =>
      (`Comparison, ns ++ k, ns ++ k, "theorem")
    owners env (← importModules imports {} (level := .exported)) (rows ++ additions)
      matchers ((ns, chain) :: groups)
    let isolated ← importModules #[{module := chain ++ `Thread.PoolLazyS4Chain.Thms}] {}
    unless isolated.contains `SSA.V12a1dcfa.SC.Pool.givenChainOk_of &&
        !isolated.contains `SSA.Ve0e5f17e.SC.Pool.FwdAt &&
        !isolated.contains `SSA.Vc44d1a9d.SC.Pool.FwdAt do
      throw <| IO.userError "The probe proof must be independent of later revisions"
  dump env history orig rows matchers
