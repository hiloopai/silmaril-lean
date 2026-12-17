module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Audit the finite reachability API alongside Neel Krishnaswami's simulation
and the standard heap. Check private proof references and replay in both orders. -/

open Lean

private def clients := #[`tests.ssa.«lazy-reach».Clients, `tests.ssa.«lazy-reach».Examples,
  `tests.ssa.«unif-counting».Clients, `tests.ssa.«unif-counting».Examples]
private def topics := [`Silmaril.SSA.LazyReach, `Silmaril.Proofs.SSA.LazyReach]

private def owners (env visible : Environment) : IO Unit := do
  let ver := `SSA.Pool.LazyReach
  let owner := fun (n m : Name) =>
    (env.getModuleIdx? m).isSome && env.getModuleIdxFor? n == env.getModuleIdx? m
  for k in [`State, `Path, `Related] do
    let n := ver ++ k
    unless visible.contains n && owner n `Silmaril.SSA.LazyReach.Defs do
      throw <| IO.userError s!"Incorrect owner for {n}"
  for k in [`Path.reach, `Path.out, `Path.of_reach, `shown_of_reach, `simulate,
      `bot_slot, `inner_bot, `back_reach, `back_reach_start] do
    let n := ver ++ k
    let p := ver ++ `Proofs ++ k
    let body := `Silmaril.Proofs.SSA.LazyReach.Finite
    let api := `Silmaril.SSA.LazyReach.Thms
    let some thm := env.find? n | throw <| IO.userError s!"Missing {n}"
    let some impl := env.find? p | throw <| IO.userError s!"Missing {p}"
    unless owner n api && owner p body &&
        visible.contains n && !visible.contains p && thm.isTheorem && impl.isTheorem &&
        thm.type == impl.type && thm.levelParams == impl.levelParams &&
        (thm.value? true).map Expr.eta == some (mkConst p (impl.levelParams.map Level.param)) do
      throw <| IO.userError s!"Incorrect proof reference or owner for {n}"

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  owners env (← importModules imports {} (level := .exported))
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless clients.contains m.module || topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      roots := roots.insert c.name

  let mut todo := roots.toList.toArray
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut axs : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if all.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsafe or partial dependency {n}"
    all := all.insert n c
    if c.isAxiom then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved axiom {n}"
      axs := axs.insert n
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
    if let .inductInfo v := c then
      for dep in v.all ++ v.ctors do todo := todo.push dep
    if let .recInfo v := c then
      for dep in v.all do todo := todo.push dep
      for r in v.rules do
        for dep in r.rhs.getUsedConstantsAsSet do todo := todo.push dep

  let mut seen : NameHashSet := {}
  let mut repeats : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let some orig := all[c.name]? | continue
      unless c == orig do throw <| IO.userError s!"Different record for {c.name} in {m.module}"
      if seen.contains c.name then
        unless !(`SSA.Pool.LazyReach).isPrefixOf c.name && c.isTheorem && generated c.name do
          throw <| IO.userError s!"Repeated {c.name}"
        repeats := repeats.insert c.name
      seen := seen.insert c.name
  unless all.size == seen.size do throw <| IO.userError "Missing owners"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and checked {all.size} records, \
    including {repeats.size} identical generated repeats. Axioms {axs.toList}."

  return all

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[`Silmaril.SSA.LazyReach.Thms, `Silmaril.SSA.KrishnaswamiUnifCounting.Thms,
    `Silmaril.SSA.StandardLazyBack.Thms] ++ clients
  let forward ← check order
  let backward ← check order.reverse
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
