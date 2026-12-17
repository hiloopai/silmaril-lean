module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the rooted meet header alongside Neel Krishnaswami's calculus and
the earlier minimal-heap test. Include private bodies in both orders. -/

open Lean

private def api := `Silmaril.SSA.RootedMeet
private def proofs := `Silmaril.Proofs.SSA.RootedMeet
private def clients := #[`tests.ssa.«rooted-meet».Clients, `tests.ssa.«rooted-meet».Limits]
private def earlier := [
  (`SSA.Ref.Der, `Silmaril.SSA.Krishnaswami.Ref.Sound.Defs),
  (`SSA.BasePreservation.Visibility.Reachable, `Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs),
  (`SSA.EntryRetractions.ambiguous_of_disjoint, `Silmaril.SSA.EntryRetractions.Thms),
  (`SSA.RecordBasis.core, `Silmaril.SSA.RecordBasis.Defs),
  (`SSA.RecordObstruction.Edge, `Silmaril.SSA.RecordObstruction.Defs),
  (`SSA.RecordBasis.EqAt, `Silmaril.SSA.RecordBasis.Defs),
  (`SSA.RecordBasis.meet_core_iff, `Silmaril.SSA.RecordBasis.Thms)]

private def check (order : Array Name) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let visible ← importModules imports {} (level := .exported)
  for (n, owner) in earlier ++ [
      (`SSA.RootedMeet.Below, api ++ `Defs),
      (`SSA.RootedMeet.twoStep, api ++ `Defs),
      (`SSA.RootedMeet.path_iff_two, api ++ `Thms),
      (`SSA.RootedMeet.meet_loc_iff, api ++ `Thms),
      (`SSA.RootedMeet.meet_of_separates, api ++ `Thms),
      (`SSA.RootedMeet.meet_terminal, api ++ `Thms)] do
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
      if m.module == api ++ `Thms && (`SSA.RootedMeet).isPrefixOf c.name then
        let some e := c.value? true | throw <| IO.userError s!"Missing proof of {c.name}"
        let .const p _ := e.eta | throw <| IO.userError s!"Indirect proof of {c.name}"
        let some body := env.find? p | throw <| IO.userError s!"Missing {p}"
        unless c.isTheorem && body.isTheorem && visible.contains c.name && !visible.contains p &&
            (`SSA.RootedMeet.Proofs).isPrefixOf p && c.type == body.type &&
            c.levelParams == body.levelParams do
          throw <| IO.userError s!"Wrong proof or visibility for {c.name}"
      unless (`SSA.RootedMeet).isPrefixOf (privateToUserName c.name) && !roots.contains c.name do
        throw <| IO.userError s!"Unexpected name or repeated root {c.name}"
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
        unless !roots.contains c.name && c.isTheorem && generated do throw <| IO.userError s!"Repeated {c.name}"
  for (n, _) in earlier do
    unless all.contains n do throw <| IO.userError s!"Outside the closure: {n}"
  for (n, owner) in [
      (`SSA.RootedMeet.Clients.tip, clients[0]!),
      (`SSA.RootedMeet.Clients.cycle_fixed, clients[0]!),
      (`SSA.RootedMeet.Clients.chain, clients[0]!),
      (`SSA.RootedMeet.Clients.terminal_derivation, clients[0]!),
      (`SSA.RootedMeet.Clients.projection, clients[0]!),
      (`SSA.RootedMeet.Limits.Sharp.sharp, clients[1]!),
      (`SSA.RootedMeet.Limits.Two.need_three, clients[1]!),
      (`SSA.RootedMeet.Limits.Two.misses_core, clients[1]!),
      (`SSA.RootedMeet.Limits.unrooted, clients[1]!)] do
    unless roots.toList.any (fun x => privateToUserName x == n &&
        env.getModuleIdxFor? x == env.getModuleIdx? owner) do
      throw <| IO.userError s!"Missing client: {n}"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for (n, _) in all do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and {all.size} constants. Axioms {allowed.filter all.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[`Silmaril.SSA.RecordBasis.Example.Thms, `Silmaril.SSA.EntryRetractions.Thms,
    api ++ `Thms]
  check (order ++ clients)
  check (order.reverse ++ clients.reverse)
