module

import ForwardAudit
meta import ForwardAudit

/-! Compare the frame and stage declarations of Neel Krishnaswami at
cf4d4394. See NOTICES/KrishnaswamiSSA. -/

open Lean ForwardAudit

private def topic := `Silmaril.SSA.KrishnaswamiStageInvariant
private def stageVersion := `SSA.Vcf4d4394
private def inv := `PoolLazyS4Inv
private def frame := `PoolLazyS4Frame

private def extra : List Auxiliary := Id.run do
  let impl := `Silmaril.Proofs.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame
  let helper := `SC.Pool.s4f_frame_part
  let body := Name.num (`_private ++ impl) 0 ++ stageVersion ++ helper
  let orig := Name.num (`_private ++ source frame) 0 ++ `SSA ++ helper
  let names := [`slotOwn.match_1, `slotOwn._sparseCasesOn_1, `OLRd._sizeOf_1,
    `OLRd._sizeOf_inst, `OLRd.ctorIdx, `OLRd.mk.inj, `OLRd.mk.injEq,
    `OLRd.mk.noConfusion, `OLRd.mk.sizeOf_spec, `OLRd.noConfusion, `OLRd.noConfusionType]
  return ⟨frame, orig, body, impl⟩ :: names.map (fun n =>
    ⟨inv, `SSA.SC.Pool ++ n, stageVersion ++ `SC.Pool ++ n, topic ++ `Thread ++ inv ++ `Defs⟩)

-- These inputs changed meaning while retaining their names in the source.
-- Compare their types, constructors and data values under the same map.
private def dependencies : Array (Name × Name × Name × String) := Id.run do
  let free := `SSA.Ve2a996fe.SC.Pool
  let prod := `SSA.V0ec8184a.SC.Pool
  let groups : List (Name × Name × List (Name × String)) := [
    (free, `PoolLazy, [(`LzThr, "inductive"), (`LzThr.out, "ctor"),
      (`LzThr.own, "ctor"), (`LzThr.resume, "ctor"), (`LzSt.shown, "def"),
      (`Env.rest, "def"), (`Env.lazy, "def"), (`Env.restMulAction, "instance"),
      (`Env.lazyMulAction, "instance")]),
    (free, `PoolLazyBack, [(`Env.lazyOf, "abbrev"), (`Env.lazyOfMulAction, "instance"),
      (`BackInv, "structure"), (`BackInv.mk, "ctor")]),
    (free, `PoolLazyPreStart, [(`PreStart, "structure"), (`PreStart.mk, "ctor")]),
    (prod, `PoolLazyFwd, [(`FwdAt, "structure"), (`FwdAt.mk, "ctor"),
      (`FwdAt.prodR, "projection"), (`FwdStartOk, "def"), (`FwdStepOk, "def"),
      (`FwdMoveTo, "def"), (`FwdMoveOk, "def")]),
    (prod, `PoolLazyFwdStart, [(`fwdStartOk, "theorem")]),
    (prod, `PoolLazyS4, [(`FwdRunOk, "def")])]
  let mut result := #[]
  for (ns, stem, keys) in groups do
    for (key, tag) in keys do
      result := result.push (stem, `SSA.SC.Pool ++ key, ns ++ key, tag)
  return result

private def inventory (env : Environment) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (stem, n, _, _) in rows do expected := expected.insert n (source stem)
  for a in extra do expected := expected.insert a.src (source a.stem)
  for m in env.header.modules, data in env.header.moduleData do
    if m.module == source frame || m.module == source inv then
      for c in data.constants do
        unless expected.find? c.name == some m.module do
          throw <| IO.userError s!"Unexpected or duplicate source declaration {c.name}"
        expected := expected.erase c.name
  unless expected.isEmpty do throw <| IO.userError "Missing source declarations"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for earlier in tables do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let _ :: n :: p :: _ :: _ := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  for (_, n, p, _) in dependencies do
    unless history.find? n == some p do throw <| IO.userError s!"Wrong inherited owner for {n}"
  for key in [`Colours, `RStart, `Rd, `Rounds] do
    let n := `SSA.SC.Pool ++ key
    history := history.insert n n
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    let tag := if k == "projection" && (`SSA.SC.Pool.OLRd).isPrefixOf n.toName then "def" else k
    rows := rows.push (stem.toName, n.toName, p.toName, tag)
  unless rows.size == 69 do throw <| IO.userError "Wrong table size"
  let order := #[topic ++ `Thms, topic ++ `Thread ++ frame ++ `Thms, topic ++ `Thread ++ inv ++ `Thms,
    `Silmaril.SSA.KrishnaswamiForwardHeap.Thms, `Silmaril.SSA.KrishnaswamiForwardGuard.Thms]
  let mods ← match mode with
    | "source" => pure #[source inv]
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then inventory env rows
  else
    let ns := stageVersion ++ `SC.Pool.Comparison
    let additions := #[`takesPool_iff, `framedProbe].map fun k =>
      (`Comparison, ns ++ k, ns ++ k, "theorem")
    owners env (← importModules imports {} (level := .exported)) (rows ++ additions)
      extra [(ns, topic), (stageVersion, topic ++ `Thread)]
    -- Confirm the conditional proof calls the entry theorem for the real product relation.
    let some proof := env.find? `SSA.Vcf4d4394.SC.Pool.proof_fwdRunOk_of
      | throw <| IO.userError "Missing run proof"
    unless proof.getUsedConstantsAsSet.contains `SSA.V0ec8184a.SC.Pool.fwdStartOk do
      throw <| IO.userError "Unexpected forward entry theorem"
  dump env history orig (rows ++ dependencies) extra
