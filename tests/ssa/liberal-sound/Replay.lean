module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay Neel Krishnaswami's liberal soundness proofs and independent clients
in both orders. Include all generated declarations and hidden proofs. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiLiberalSound
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiLiberalSound
private def clients := #[`tests.ssa.«liberal-sound».Clients, `tests.ssa.«liberal-sound».Return,
  `tests.ssa.«liberal-sound».Forward]

private def check (order : Array Name) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throw <| IO.userError s!"Missing {topic ++ suffix}"
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module || clients.contains m.module do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
    for c in data.constants do
      roots := roots.insert c.name
  let mut todo := roots.toList.toArray
  let mut all : Std.HashMap Name ConstantInfo := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some n := todo.back? do
    todo := todo.pop
    if all.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throw <| IO.userError s!"Disallowed dependency {n}"
    all := all.insert n c
    for d in c.getUsedConstantsAsSet do todo := todo.push d
    if let .inductInfo i := c then
      for d in i.all ++ i.ctors do todo := todo.push d
    if let .recInfo r := c then
      for d in r.all do todo := todo.push d
      for rule in r.rules do
        for d in rule.rhs.getUsedConstantsAsSet do todo := todo.push d
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let some expected := all[c.name]? | continue
      unless expected == c do throw <| IO.userError s!"Conflicting records for {c.name}"
      unless env.getModuleIdxFor? c.name == env.getModuleIdx? m.module do
        -- Lean can regenerate identical match congruences and equations.
        let last := c.name.getString!
        let generated := last == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
          last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
        unless c.isTheorem && generated do throw <| IO.userError s!"Repeated {c.name}"
  for n in [`SSA.V6807f849.SC.Pool.LibJoinX, `SSA.Vc314fd3e.SC.Pool.FwdHyp,
      `SSA.Ve4af7af9.SC.Pool.libJoinF_move, `SSA.Ve4af7af9.SC.Pool.fwdStartOk] do
    unless all.contains n do throw <| IO.userError s!"Outside the closure: {n}"
  for (n, owner) in [
      (`SSA.Ve4af7af9.SC.Pool.Clients.visible_iff, clients[0]!),
      (`SSA.GuardedLiberalJoin.Detach.Clients.marked_detach, clients[0]!),
      (`SSA.Ve4af7af9.SC.Pool.Return.forced_step, clients[1]!),
      (`SSA.Ve4af7af9.SC.Pool.Clients.empty_tables, clients[2]!)] do
    unless roots.toList.any (fun x => privateToUserName x == n &&
        env.getModuleIdxFor? x == env.getModuleIdx? owner) do
      throw <| IO.userError s!"Missing client: {n}"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and {all.size} constants. Axioms {allowed.filter all.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[`Silmaril.SSA.KrishnaswamiUnifForward.Thms, api ++ `Thms,
    `Silmaril.SSA.GuardedLiberalJoin.Detach.Thms]
  check (order ++ clients)
  check (order.reverse ++ clients.reverse)
