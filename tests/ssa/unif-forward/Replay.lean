module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check owners in the proof closure of both versions of Neel Krishnaswami's
SC forward relation and the independent clients. Include private bodies. -/

open Lean

private def clients := #[`tests.ssa.«unif-forward».Clients, `tests.ssa.«unif-forward».History,
  `tests.ssa.«unif-forward».Examples, `tests.ssa.«unif-forward».Tight,
  `tests.ssa.«lazy-reach».Clients, `tests.ssa.«lazy-reach».Examples,
  `tests.ssa.«pool-tight».Replay, `tests.ssa.«unif-counting».Clients, `tests.ssa.«unif-counting».Examples]
private def topics := [`Silmaril.SSA.KrishnaswamiUnifForward, `Silmaril.Proofs.SSA.KrishnaswamiUnifForward,
  `Silmaril.SSA.PoolTight, `Silmaril.Proofs.SSA.PoolTight, `Silmaril.SSA.LazyReach, `Silmaril.Proofs.SSA.LazyReach]

-- The independent entry proof is deliberately absent from both author tables.
private def checkEntry (env visible : Environment) : IO Unit := do
  let ns := `SSA.Vc314fd3e.SC.Pool.Comparison
  let n := ns ++ `originalStart
  let p := ns ++ `proof_originalStart
  let some thm := env.find? n | throw <| IO.userError s!"Missing {n}"
  let some impl := env.find? p | throw <| IO.userError s!"Missing {p}"
  let owner := fun (k m : Name) =>
    (env.getModuleIdx? m).isSome && env.getModuleIdxFor? k == env.getModuleIdx? m
  unless owner n `Silmaril.SSA.KrishnaswamiUnifForward.Comparison.Thms &&
      owner p `Silmaril.Proofs.SSA.KrishnaswamiUnifForward.Comparison &&
      visible.contains n && !visible.contains p && thm.isTheorem && impl.isTheorem &&
      thm.type == impl.type && thm.levelParams == impl.levelParams &&
      (thm.value? true).map Expr.eta == some (mkConst p (impl.levelParams.map Level.param)) do
    throw <| IO.userError s!"Incorrect owner or proof reference for {n}"

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  checkEntry env (← importModules imports {} (level := .exported))
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless clients.contains m.module || topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      roots := roots.insert c.name

  -- The two proofs have the same statement and universe parameters.
  let author := `SSA.Vc314fd3e.SC.Pool.back_reach_gh
  let comparison := `SSA.Vc314fd3e.SC.Pool.Clients.fromOnePath
  let [name] := roots.toList.filter (fun n => privateToUserName n == comparison)
    | throw <| IO.userError s!"Missing or ambiguous {comparison}"
  let some c := env.find? name | throw <| IO.userError s!"Missing {name}"
  let some a := env.find? author | throw <| IO.userError s!"Missing {author}"
  unless c.isTheorem && a.isTheorem && c.type == a.type && c.levelParams == a.levelParams do
    throw <| IO.userError "The finite simulation statements differ"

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
        -- A new proof can request an equation or congruence theorem for
        -- an imported declaration. Each copy must match the whole record.
        let parent := c.name.getPrefix
        unless c.isTheorem && generated c.name && env.contains parent && !roots.contains parent &&
            !(`SSA.Vc314fd3e).isPrefixOf c.name && !(`SSA.V9a240ab8).isPrefixOf c.name do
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
  let order := #[`Silmaril.SSA.KrishnaswamiUnifForward.Thms, `Silmaril.SSA.PoolTight.Thms,
    `Silmaril.SSA.LazyReach.Thms, `Silmaril.SSA.KrishnaswamiUnifCounting.Thms,
    `Silmaril.SSA.StandardLazyBack.Thms] ++ clients
  let forward ← check order
  let backward ← check order.reverse
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
