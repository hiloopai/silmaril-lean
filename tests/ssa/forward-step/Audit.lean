module

import ForwardAudit
meta import ForwardAudit

/-! Compare Neel Krishnaswami's round-step API and inherited hypotheses at
15c66f83, including the four proof matchers. See NOTICES/KrishnaswamiSSA. -/

open Lean ForwardAudit

private def release := `Silmaril.SSA.KrishnaswamiForwardStep
private def ns := `SSA.V15c66f83.SC.Pool
private abbrev Row := Name × Name × Name × String

private def matchers : List Auxiliary := Id.run do
  let mut result := []
  for (stem, thm) in [(`PoolLazyFwdStepRet, `fwdStep_ret), (`PoolLazyFwdStepSkel, `fwdAt_step_names)] do
    let owner := `Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread ++ stem
    let impl := Name.num (`_private ++ owner) 0 ++ ns ++ Name.mkSimple ("proof_" ++ thm.toString)
    for k in [`match_1_1, `match_1_3] do
      result := ⟨stem, `SSA.SC.Pool ++ thm ++ k, impl ++ k, owner⟩ :: result
  return result

private def readRows (path : String) : IO (Array Row) := do
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let stem :: n :: p :: k :: _ := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  return rows

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  let mut preceding : NameMap Row := {}
  for table in tables do
    for (stem, n, p, k) in ← readRows table do
      history := history.insert n p
      preceding := preceding.insert n (stem, n, p, k)
  let rows ← readRows path
  unless rows.size == 100 do throw <| IO.userError "Incomplete forward-step table"
  let order := #[release ++ `Thms, `Silmaril.SSA.KrishnaswamiFreeShown.Thms,
    `Silmaril.SSA.KrishnaswamiForwardGuard.Thms, `Silmaril.SSA.KrishnaswamiForwardChain.Thms,
    root ++ `Thms]
  let mods ← match mode with
    | "source" => pure (#[`PoolLazyFwdStep, `PoolLazyFwdEnv, `PoolLazyFwdThr, `PoolLazyS4].map source)
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  -- A changed carrier prefix can hide an older *exact* entry for a
  -- named theorem. Check the owners and all three proof-body uses.
  for (caller, key) in [(`fwdEnv_E_quiet_start, `PreStart.move),
      (`fwdStep_ret, `PreStart.step_of_free), (`fwdPhase_step, `PreStart.step_of_free)] do
    let src := `SSA.SC.Pool ++ key
    let dest := `SSA.Ve2a996fe.SC.Pool ++ key
    unless preceding.find? src == some (`PoolLazyPreKeep, src, dest, "theorem") &&
        history.find? src == some dest do throw <| IO.userError s!"Stale owner of {src}"
    let target := if orig then src else dest
    let owner := if orig then source `PoolLazyPreKeep
      else `Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
    let impl := if orig then `SSA.SC.Pool ++ caller else ns ++ Name.mkSimple ("proof_" ++ caller.toString)
    let some c := env.find? impl | throw <| IO.userError s!"Missing {impl}"
    unless env.getModuleIdxFor? target == env.getModuleIdx? owner &&
        c.getUsedConstantsAsSet.contains target do throw <| IO.userError s!"Missing {target} in {impl}"
  if orig then
    let earlier := (preceding.toList.map Prod.snd).filter fun row =>
      [`PoolLazyFwd, `PoolLazyS4].contains row.1
    sourceInventory env (rows ++ earlier.toArray) matchers
  else
    let mut count := 0
    for (_, stem, n, p, kind) in preceding.toList do
      unless (`SSA.Ve2a996fe.SC.Pool).isPrefixOf p do continue
      let owner := `Silmaril.SSA.KrishnaswamiFreeShown.Thread ++ stem ++
        (if kind == "theorem" then `Thms else `Defs)
      unless env.contains p && env.getModuleIdxFor? p == env.getModuleIdx? owner &&
          history.find? n == some p do throw <| IO.userError s!"Wrong free-copy owner for {n}"
      count := count + 1
    unless count == 261 do throw <| IO.userError "Incomplete free-copy history"
    owners env (← importModules imports {} (level := .exported)) rows matchers
      [(ns, release ++ `Thread)]
    for v in [`SSA.V79f482db, `SSA.Ve0e5f17e, `SSA.Vc44d1a9d, `SSA.Ve2a996fe] do
      let some law := env.find? (v ++ `SC.Pool.FwdStepOk)
        | throw <| IO.userError s!"Missing step obligation in {v}"
      let uses := law.getUsedConstantsAsSet
      for k in [v ++ `SC.Pool.FwdAt, `SSA.Vc314fd3e.SC.Pool.FwdHyp,
          `SSA.V79f482db.SC.Pool.CopyKept, `SSA.V2a3fbcd1.SC.Pool.SafeActs] do
        unless uses.contains k do throw <| IO.userError s!"Missing premise {k} in {v}"
    let step ← importModules #[{module := release ++ `Thread.PoolLazyFwdStep.Thms}] {}
    unless step.contains (ns ++ `fwdStepOk) && !step.contains (ns ++ `FwdHeapInv) &&
        !step.contains (ns ++ `FwdEnvOldOk) do
      throw <| IO.userError "Round steps must be independent of the residual move obligations"
    let some proof := env.find? (ns ++ `proof_fwdStepOk) | throw <| IO.userError "Missing step proof"
    let used := proof.getUsedConstantsAsSet
    for k in [`fwdStepOk_of_cases, `fwdStep_ret, `fwdStep_act, `fwdStep_fork, `fwdStep_newlock,
        `fwdStep_acquire, `fwdStep_rel, `fwdStep_destroy, `fwdStep_stop, `fwdStep_join, `fwdStep_detach] do
      unless used.contains (ns ++ k) do throw <| IO.userError s!"Missing round case {k}"
  -- Check the inherited fields and the bodies behind the obligation names.
  let mut premises := #[]
  for key in [`BackHyp.mk, `FwdHyp.mk, `FwdAt.mk, `CopyKept, `SafeActs, `LzSt.shown,
      `FwdStartOk, `FwdStepOk, `FwdMoveTo, `FwdMoveEnvOk, `FwdMoveThrOk, `FwdMoveContOk,
      `FwdMoveOk, `FwdRunOk] do
    let some row := preceding.find? (`SSA.SC.Pool ++ key) | throw <| IO.userError s!"Missing {key}"
    premises := premises.push row
  dump env history orig (rows ++ premises) matchers
