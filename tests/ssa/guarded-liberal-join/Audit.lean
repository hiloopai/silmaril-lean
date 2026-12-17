module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Audit the independent guarded join alongside Neel Krishnaswami's
released statement. Include private bodies and replay both import orders. -/

open Lean

private def api := `Silmaril.SSA.GuardedLiberalJoin
private def proofs := `Silmaril.Proofs.SSA.GuardedLiberalJoin
private def clients := #[`tests.ssa.«guarded-liberal-join».Clients, `tests.ssa.«guarded-liberal-join».Collection]

private def check (order : Array Name) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let visible ← importModules imports {} (level := .exported)
  let released := `Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk
  for (n, owner) in [
      (`SSA.V6807f849.SC.Pool.LibJoinX, released ++ `Defs),
      (`SSA.V6807f849.SC.Pool.libJoinX_step, released ++ `Thms),
      (`SSA.V6807f849.SC.Pool.transfer_move, released ++ `Thms),
      (`SSA.GuardedLiberalJoin.Guarded, api ++ `Defs),
      (`SSA.GuardedLiberalJoin.step_freshOrEmpty, api ++ `Thms),
      (`SSA.GuardedLiberalJoin.inherited_reflectsEmpty, api ++ `Thms),
      (`SSA.GuardedLiberalJoin.Detach.not_fresh, api ++ `Detach.Thms)] do
    unless visible.contains n && env.getModuleIdxFor? n == env.getModuleIdx? owner do
      throw <| IO.userError s!"Wrong owner or visibility for {n}"
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throw <| IO.userError s!"Missing {topic ++ suffix}"
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module || clients.contains m.module do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
    for c in data.constants do
      if api.isPrefixOf m.module && m.module.getString! == "Thms" &&
          (`SSA.GuardedLiberalJoin).isPrefixOf c.name then
        let p := c.name.getPrefix ++ `Proofs ++ Name.mkSimple c.name.getString!
        let some body := env.find? p | throw <| IO.userError s!"Missing {p}"
        unless c.isTheorem && body.isTheorem && visible.contains c.name && !visible.contains p &&
            c.type == body.type && (c.value? true).map Expr.eta == some (mkConst p (c.levelParams.map Level.param)) do
          throw <| IO.userError s!"Wrong proof or visibility for {c.name}"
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
  for n in [`SSA.V6807f849.SC.Pool.LibJoinX, `SSA.V6807f849.SC.Pool.libJoinX_step,
      `SSA.V6807f849.SC.Pool.transfer_move] do
    unless all.contains n do throw <| IO.userError s!"Outside the closure: {n}"
  for (n, owner) in [
      (`SSA.GuardedLiberalJoin.Clients.reachable, clients[0]!),
      (`SSA.GuardedLiberalJoin.Clients.detach_then_return, clients[0]!),
      (`SSA.GuardedLiberalJoin.Collection.no_target, clients[1]!)] do
    unless roots.toList.any (fun x => privateToUserName x == n &&
        env.getModuleIdxFor? x == env.getModuleIdx? owner) do
      throw <| IO.userError s!"Missing client: {n}"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and {all.size} constants. Axioms {allowed.filter all.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[`Silmaril.SSA.KrishnaswamiUnifCounting.Thms, api ++ `Detach.Thms]
  check (order ++ clients)
  check (order.reverse ++ clients.reverse)
