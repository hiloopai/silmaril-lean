module

import ForwardAudit
import Lean.Util.FoldConsts
meta import ForwardAudit

/-! Compare the thread cases in Neel Krishnaswami's two forward editions.
The comparison is part of Silmaril's adaptation. -/

open Lean ForwardAudit

private def topic := `Silmaril.SSA.KrishnaswamiForwardThreads
private def groups :=
  [(`SSA.V13afee2b, topic ++ `Thread), (`SSA.V3d458426, topic ++ `PrivateSlots)]

-- The legacy source exposes a few decision-tree matchers of theorem bodies.
-- Module-system elaboration puts them in the private proof layer.
private def matchers (final : Bool) : List Auxiliary := Id.run do
  let (version, group) := if final then (`SSA.V3d458426, `PrivateSlots)
    else (`SSA.V13afee2b, `Thread)
  let shared := [(`PoolLazyFwdThrDetachB, `ftd_own_copy, `match_1_3),
                 (`PoolLazyFwdThrStopB, `ftsDeferOk, `match_1_1)]
  let earlier := [(`PoolLazyFwdStepSkel, `fwdAt_step_names, `match_1_1),
                  (`PoolLazyFwdStepSkel, `fwdAt_step_names, `match_1_3),
                  (`PoolLazyFwdStepRet, `fwdStep_ret, `match_1_1),
                  (`PoolLazyFwdStepRet, `fwdStep_ret, `match_1_3),
                  (`PoolLazyFwdThrBase, `fwdThrBaseOk, `match_1_2)]
  return (if final then shared ++ earlier else shared).map fun (stem, n, suffix) =>
    let owner := `Silmaril.Proofs.SSA.KrishnaswamiForwardThreads ++ group ++ stem
    let ns := Name.num (`_private ++ owner) 0 ++ version ++ `SC.Pool
    let pf := Name.mkSimple ("proof_" ++ n.getString!)
    -- The imported base cases occupy an additional matcher name on the public side.
    let target := if n == `fwdThrBaseOk then `match_1_3 else suffix
    ⟨stem, `SSA.SC.Pool ++ n ++ suffix, ns ++ pf ++ target, owner⟩

-- These local helpers of the token proof must use the new relation.
private def hidden : List Auxiliary := Id.run do
  let stem := `PoolLazyFwdTok
  let owner := `Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.PrivateSlots ++ stem
  let names := [`tk_bigJoin_sub, `tk_slot_sub, `tk_libPart_smul, `FwdAt.tk_prodR,
    `tk_cfg_ext, `tk_cfg0_smul, `FwdAt.tk_rest0, `FwdAt.tk_prod0, `TkEntTok,
    `EAct.tk_entTok, `TkEntTok.mem, `TkEntTok.match_1, `TkEntTok._sparseCasesOn_1]
  return names.map fun n =>
    let target := if n == `EAct.tk_entTok then `SSA.Pool else `SSA.V3d458426.SC.Pool
    let src := Name.num (`_private ++ source stem) 0 ++ `SSA.SC.Pool ++ n
    let dst := Name.num (`_private ++ owner) 0 ++ target ++ n
    ⟨stem, src, dst, owner⟩

private def inventory (env : Environment) (rows : Array (Name × Name × Name × String))
    (extra : List Auxiliary) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (stem, n, _, _) in rows do expected := expected.insert n (source stem)
  for a in extra do expected := expected.insert a.src (source a.stem)
  let mut found : NameHashSet := {}
  for m in env.header.modules, md in env.header.moduleData do
    for c in md.constants do
      if let some owner := expected.find? c.name then
        unless owner == m.module && !found.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate source owner for {c.name}"
        found := found.insert c.name
      else if expected.contains c.name.getPrefix then
        let k := c.name.getString!
        unless c.isTheorem && (k.startsWith "_simp_" || k == "congr_simp" ||
            c.name == `SSA.SC.Pool.ftrN.eq_1) do
          throw <| IO.userError s!"Unmapped auxiliary {c.name}"
  unless found.size == rows.size + extra.length do
    throw <| IO.userError "Missing source declarations"

private abbrev Row := Name × Name × Name × String

-- Compute the affected commands from the original *compiled* terms independently
-- of the source splitter. Constructor types matter even if a type former is unchanged.
private def impact (env : Environment) (rows : Array Row) (final : Bool) : IO Unit := do
  let mut modules : NameHashSet := {}
  for (stem, _, _, _) in rows do modules := modules.insert (source stem)
  let mut users : Std.HashMap Name (List Name) := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless modules.contains m.module do continue
    for c in data.constants do
      let mut deps := c.getUsedConstantsAsSet
      if let .inductInfo i := c then
        for d in i.ctors do deps := deps.insert d
      for n in deps do users := users.insert n (c.name :: users.getD n [])
  let mut todo := #[`SSA.SC.Pool.FwdAt]
  let mut changed : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if changed.contains n then continue
    changed := changed.insert n
    todo := todo ++ (users.getD n []).toArray
  unless changed.size == (if final then 254 else 248) do
    throw <| IO.userError "Different impact of the state relation"
  for (stem, n, p, _) in rows do
    if final then
      let needsOwner := changed.contains n || stem == `PoolLazyFwdPriv
      unless needsOwner == (`SSA.V3d458426).isPrefixOf p do
        throw <| IO.userError s!"Wrong version of {n}"
  let unlisted := changed.toList.filter fun n => !rows.any (fun row => row.2.1 == n)
  unless unlisted.length == 3 && unlisted.all isPrivateName do
    throw <| IO.userError "An affected public declaration is missing"

-- Compare dependencies at the boundaries of the named theorems in the
-- forward files. A hidden body and its public header have the same key.
private def references (env : Environment) (rows : Array Row) (orig allSSA : Bool) : IO Unit := do
  let mut keys : NameMap Name := {}
  if allSSA then
    for m in env.header.moduleData do
      for c in m.constants do
        if c.isTheorem && c.name.getRoot == `SSA && !c.name.isInternal then
          keys := keys.insert c.name c.name
  for (_, n, p, k) in rows do
    unless k == "theorem" || k == "projection" do continue
    keys := keys.insert (if orig then n else p) p
    if !orig && k == "theorem" then
      keys := keys.insert (p.getPrefix ++ Name.mkSimple ("proof_" ++ p.getString!)) p
  for (s, n, p, k) in rows do
    unless k == "theorem" do continue
    let some (_, family) := groups.find? (fun g => g.1.isPrefixOf p) | continue
    let impl := family.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA ++ s
    let owner := if orig then source s else impl
    let start := if orig then n else p
    let mut todo := #[start]
    let mut visited : NameHashSet := {}
    let mut found : NameHashSet := {}
    while let some d := todo.back? do
      todo := todo.pop
      if visited.contains d then continue
      visited := visited.insert d
      if let some key := keys.find? d then
        if p != key then
          found := found.insert key
          continue
      unless d == start || env.getModuleIdxFor? d == env.getModuleIdx? owner do continue
      let some info := env.find? d | throw <| IO.userError s!"Missing reference {d}"
      unless info.isTheorem || isPrivateName d do continue
      if let some v := info.value? true then todo := todo ++ v.getUsedConstants
    let sorted := (found.toList.map (·.toString)).mergeSort (· ≤ ·)
    IO.println (toJson ("uses", p, sorted)).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: imports :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for earlier in tables do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let _ :: n :: p :: _ :: _ := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  let mut stems : NameHashSet := {}
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
    stems := stems.insert stem.toName
  let final := rows.any fun row => (`SSA.V3d458426).isPrefixOf row.2.2.1
  let promoted := rows.filter fun row => groups.any fun g => g.1.isPrefixOf row.2.2.1
  unless promoted.size == (if final then 307 else 126) do throw <| IO.userError "Incomplete table"
  let order := (← IO.FS.lines imports).map String.toName ++
    #[topic ++ `Thread.Thms, topic ++ `PrivateSlots.Thms, topic ++ `Thms]
  let mods ← match mode with
    | "source" => pure (stems.toList.toArray.map source)
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  let extra := matchers final ++ if final then hidden else []
  if orig then
    inventory env promoted extra
    impact env rows final
  else
    owners env (← importModules imports {} (level := .exported)) promoted extra groups
  dump env history orig rows extra
  references env rows orig false
  IO.println "SSA references"
  references env rows orig true
