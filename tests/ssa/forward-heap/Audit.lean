module

import ForwardAudit
meta import ForwardAudit

/-! Compare Neel Krishnaswami's two SC product editions and their first
owners, including the moved HeapRel. See NOTICES/KrishnaswamiSSA. -/

open Lean ForwardAudit

private def topic := `Silmaril.SSA.KrishnaswamiForwardHeap
private def product := `SSA.V0ec8184a.SC.Pool
private def heap := `SSA.V30ccd958.SC.Pool
private def pool := `SSA.SC.Pool
private abbrev Row := Name × Name × Name × String

private def proofHelper (group ns stem key suffix target : Name) : Auxiliary :=
  let m := group.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA ++ stem
  let name := key.getPrefix ++ Name.mkSimple ("proof_" ++ key.getString!)
  ⟨stem, pool ++ key ++ suffix, Name.num (`_private ++ m) 0 ++ ns ++ name ++ target, m⟩

private def helpers (last : Bool) : List Auxiliary := Id.run do
  let mut xs := [⟨`PoolLazyBackCase, pool ++ `Lbl.ent.match_1, `SSA.V292a0645.SC.Pool.Lbl.ent.match_1,
    `Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Defs⟩]
  for key in [`sdDark.reach_sdSys, `dark_cut] do
    xs := proofHelper `Silmaril.SSA.KrishnaswamiForwardChain.Thread `SSA.V12a1dcfa.SC.Pool
      `PoolLazyS4ChainLem key `match_1_1 `match_1_1 :: xs
  for (stem, key) in [(`PoolLazyFwdStepRet, `fwdStep_ret), (`PoolLazyFwdStepSkel, `fwdAt_step_names)] do
    for k in [`match_1_1, `match_1_3] do
      xs := proofHelper (topic ++ `Product) product stem key k k :: xs
  for (stem, key) in [(`PoolLazyBackPub, `back_pub_at), (`PoolLazyBackPub, `backInv_pub),
      (`PoolLazyBackOk, `backInvOk), (`PoolLazyBackOk, `backMoveOk),
      (`PoolLazyBackInvThr, `backInv_thr_out), (`PoolLazyBackInvThr, `backInv_thr_own)] do
    let (group, ns) := if last && ![`back_pub_at, `backMoveOk].contains key
      then (topic ++ `Thread, heap)
      else (`Silmaril.SSA.KrishnaswamiFreeShown.Thread, `SSA.Ve2a996fe.SC.Pool)
    let k := if stem == `PoolLazyBackOk then `_aux_1_1 else `match_1_1
    xs := proofHelper group ns stem key k (if key == `backInv_thr_own then `match_1_2 else k) :: xs
  -- Every new or edited private declaration, including the matchers for
  -- the private token predicate. Legacy files and split modules use
  -- different module prefixes for private names.
  let internal := fun (area stem orig dest : Name) =>
    let owner := `Silmaril.Proofs.SSA.KrishnaswamiForwardHeap ++ area ++ stem
    let key := Name.num (`_private ++ source stem) 0 ++ pool ++ orig
    ({stem, src := key, port := Name.num (`_private ++ owner) 0 ++ dest, owner} : Auxiliary)
  for k in [`tk_bigJoin_sub, `tk_slot_sub, `tk_libPart_smul, `FwdAt.tk_prodR, `tk_cfg_ext,
      `tk_cfg0_smul, `FwdAt.tk_rest0, `FwdAt.tk_prod0, `TkEntTok, `TkEntTok.mem,
      `TkEntTok.match_1, `TkEntTok._sparseCasesOn_1, `EAct.tk_entTok] do
    let ns := if k == `EAct.tk_entTok then `SSA.Pool else product
    xs := internal `Product `PoolLazyFwdTok k (ns ++ k) :: xs
  if last then
    for (stem, k) in [(`PoolLazyBackOk, `back_rest_thr), (`PoolLazyBackOk, `BackRestOk),
        (`PoolLazyBackInvEnv, `backInv_env_core), (`PoolLazyBackInvEnv, `backInv_env_core.match_1_8)] do
      let orig := if k == `backInv_env_core.match_1_8 then `backInv_env_core.match_1_9 else k
      xs := internal `Thread stem orig (heap ++ k) :: xs
    let stem := `PoolLazyFwdHeapInvA
    let mut keys := [`FLx.fam.match_1, `FRx.fam.match_1, `FLx.toR.match_1, `FRx.toL.match_1,
      `FLx.toR._sparseCasesOn_1, `FRx.toL._sparseCasesOn_1, `FUsed.match_1,
      `instDecidableEqFLx.decEq.match_1, `instDecidableEqFRx.decEq.match_1]
    for ty in [`FLx, `FRx] do
      for k in [`_sizeOf_1, `_sizeOf_inst, `ctorElim, `ctorElimType, `ctorIdx, `noConfusion,
          `noConfusionType] do
        keys := (ty ++ k) :: keys
    for c in [`FLx.tbl, `FLx.rst, `FRx.tbl, `FRx.rho, `FRx.r0, `FRx.ph] do
      keys := (c ++ `elim) :: keys
      if c != `FRx.r0 then keys := (c ++ `noConfusion) :: keys
    for k in keys do xs := ⟨stem, pool ++ k, heap ++ k, topic ++ `Thread ++ stem ++ `Defs⟩ :: xs
    -- The deriving handler numbers the proofs in different orders.
    -- Compare the type of each proof as well as the decider's entire value.
    for (name, perm) in [(`instDecidableEqFLx.decEq, [1, 3, 4, 5, 2, 6]),
        (`instDecidableEqFRx.decEq, [1, 3, 4, 5, 6, 7, 2, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 19, 17])] do
      let proof := fun (i : Nat) => name ++ Name.mkSimple ("_proof_" ++ toString i)
      for j in perm, i in [:perm.length] do
        xs := ⟨stem, pool ++ proof (i + 1), heap ++ proof j, topic ++ `Thread ++ stem ++ `Defs⟩ :: xs
  return xs

private def readRows (path : String) : IO (Array Row) := do
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let stem :: n :: p :: k :: _ := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  return rows

-- The shared inventory checks the eight common SC helpers. Some legacy
-- modules also emit equation theorems about their imports. Check these
-- four modules separately, still accounting for every data declaration.
private def inventory (env : Environment) (rows : Array Row) (extra : List Auxiliary) : IO Unit := do
  let also := [`PoolLazyBackOk, `PoolLazyBackInvEnv, `PoolLazyBackInvThr, `PoolLazyFwdHeapInvA]
  sourceInventory env (rows.filter fun r => !also.contains r.1) (extra.filter fun a => !also.contains a.stem)
  for stem in also do
    let mut expected : NameHashSet := {}
    for (s, n, _, _) in rows do if s == stem then expected := expected.insert n
    for a in extra do if a.stem == stem then expected := expected.insert a.src
    let mut found : NameHashSet := {}
    for m in env.header.modules, data in env.header.moduleData do
      unless m.module == source stem do continue
      for c in data.constants do
        if expected.contains c.name then
          if found.contains c.name then throw <| IO.userError s!"Duplicate {c.name}"
          found := found.insert c.name
        else if !isPrivateName c.name then
          let k := c.name.getString!
          unless c.isTheorem && (k.startsWith "eq_" || k.startsWith "_simp_" || k.startsWith "_proof_" ||
              ["else_eq", "congr_simp", "inj", "injEq", "sizeOf_spec"].contains k) do
            throw <| IO.userError s!"Unmapped source name {c.name}"
    unless found.size == expected.size do throw <| IO.userError s!"Missing declaration in {stem}"

-- Only the 25 theorem types emitted by 'deriving DecidableEq' need this
-- reduction. Both kernels check the justification. The data stays intact.
example (p : Prop) : Not p = (p → False) := rfl

private partial def expandNot (j : Json) : Json :=
  match j with
  | .arr xs =>
    if xs.size == 3 && xs[0]! == toJson "app" &&
        xs[1]! == .arr #[toJson "const", toJson "Not", .arr #[]] then
      .arr #[toJson "pi", toJson "default", expandNot xs[2]!, .arr #[toJson "const", toJson "False", .arr #[]]]
    else .arr (xs.map expandNot)
  | _ => j

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for table in tables do
    for (_, n, p, _) in ← readRows table do history := history.insert n p
  let rows ← readRows path
  let last := rows.any fun row => heap.isPrefixOf row.2.2.1
  unless rows.size == (if last then 274 else 247) do throw <| IO.userError "Incomplete edition"
  let extra := helpers last
  let order := #[topic ++ `Thms, `Silmaril.SSA.KrishnaswamiForwardStep.Thms,
    `Silmaril.SSA.KrishnaswamiFreeShown.Thms, `Silmaril.SSA.KrishnaswamiForwardGuard.Thms,
    `Silmaril.SSA.KrishnaswamiForwardChain.Thms, root ++ `Thms]
  let mods ← match mode with
    | "source" => pure (#[`PoolLazyFwdStep, `PoolLazyFwdEnv, `PoolLazyFwdThr, `PoolLazyFwdStart,
        `PoolLazyFwdCont, `PoolLazyFwdTok, `PoolLazyBackOk, `PoolLazyS4Chain].map source)
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  -- The phase proof stays at its first owner. The other two proofs
  -- were retyped for the product relation and still use the new PreStart.
  for (who, caller, key) in [(product, `fwdEnv_E_quiet_start, `PreStart.move),
      (product, `fwdStep_ret, `PreStart.step_of_free),
      (`SSA.V15c66f83.SC.Pool, `fwdPhase_step, `PreStart.step_of_free)] do
    let dest := `SSA.Ve2a996fe.SC.Pool ++ key
    unless history.find? (pool ++ key) == some dest do throw <| IO.userError s!"Stale owner of {key}"
    let impl := if orig then pool ++ caller else who ++ Name.mkSimple ("proof_" ++ caller.toString)
    let some c := env.find? impl | throw <| IO.userError s!"Missing {impl}"
    unless c.getUsedConstantsAsSet.contains (if orig then pool ++ key else dest) do
      throw <| IO.userError s!"Missing {key} in {impl}"
  if orig then inventory env rows extra
  else
    let visible ← importModules imports {} (level := .exported)
    let fresh := rows.filter fun (_, _, p, _) => product.isPrefixOf p || heap.isPrefixOf p
    owners env visible fresh extra [(product, topic ++ `Product), (heap, topic ++ `Thread)]
    for (_, n, p, _) in rows do
      unless visible.contains p do throw <| IO.userError s!"Missing public name {p}"
      unless product.isPrefixOf p || heap.isPrefixOf p || history.find? n == some p do
        throw <| IO.userError s!"Incorrect inherited name {p}"
  let (out, _) ← IO.FS.withIsolatedStreams (dump env history orig rows extra)
  for line in out.splitOn "\n" do
    if line.isEmpty then continue
    if line.startsWith "[\"SSA.SC.Pool.instDecidableEqFLx.decEq._proof_" ||
        line.startsWith "[\"SSA.SC.Pool.instDecidableEqFRx.decEq._proof_" then
      let .ok record := Json.parse line | throw <| IO.userError "Invalid helper type"
      IO.println (expandNot record).compress
    else IO.println line
