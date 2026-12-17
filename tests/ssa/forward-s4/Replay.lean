module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check both readings of S4, the independent comparison and their
dependencies. Include private bodies. See NOTICES/KrishnaswamiSSA. -/

open Lean

private def clients := #[`tests.ssa.«forward-s4».Clients, `tests.ssa.«forward-s4».Labels,
  `tests.ssa.«unif-forward».Clients, `tests.ssa.«unif-forward».History, `tests.ssa.«unif-forward».Examples]
private def topics := [`Silmaril.SSA.KrishnaswamiForwardS4, `Silmaril.Proofs.SSA.KrishnaswamiForwardS4]

-- The independent state comparison is absent from both author tables.
private def checkComparison (env visible : Environment) : IO Unit := do
  let ns := `SSA.V79f482db.SC.Pool.Comparison
  let n := ns ++ `earlierState
  let p := ns ++ `proof_earlierState
  let some thm := env.find? n | throw <| IO.userError s!"Missing {n}"
  let some impl := env.find? p | throw <| IO.userError s!"Missing {p}"
  let owner := fun (k m : Name) =>
    (env.getModuleIdx? m).isSome && env.getModuleIdxFor? k == env.getModuleIdx? m
  unless owner n `Silmaril.SSA.KrishnaswamiForwardS4.Comparison.Thms &&
      owner p `Silmaril.Proofs.SSA.KrishnaswamiForwardS4.Comparison &&
      visible.contains n && !visible.contains p && thm.isTheorem && impl.isTheorem &&
      thm.type == impl.type && thm.levelParams == impl.levelParams &&
      (thm.value? true).map Expr.eta == some (mkConst p (impl.levelParams.map Level.param)) do
    throw <| IO.userError s!"Incorrect owner or proof reference for {n}"

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order tests : Array Name) (families : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  checkComparison env (← importModules imports {} (level := .exported))
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless tests.contains m.module || families.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      roots := roots.insert c.name

  -- The source text of the run obligation did not change, but the
  -- quantified family of one-move premises belongs to a different edition.
  for (ns, other) in [(`SSA.V79f482db.SC.Pool, `SSA.V85664de6.SC.Pool),
      (`SSA.V85664de6.SC.Pool, `SSA.V79f482db.SC.Pool)] do
    let some run := env.find? (ns ++ `FwdRunOk) | throw <| IO.userError "Missing run statement"
    let deps := run.getUsedConstantsAsSet
    unless deps.contains (ns ++ `FwdMoveOk) && !deps.contains (other ++ `FwdMoveOk) do
      throw <| IO.userError "Wrong move premise"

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
            !(`SSA.V79f482db).isPrefixOf c.name && !(`SSA.V85664de6).isPrefixOf c.name do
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

/-- Optionally add `+Topic` for more SSA proof roots, `tests.ssa.…` for
clients, or full module names to check ambient copies of dependencies. -/
public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut order := #[`Silmaril.SSA.KrishnaswamiForwardS4.Thms,
    `Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms,
    `Silmaril.SSA.KrishnaswamiUnifForward.Thms] ++ clients
  let mut families := topics
  let mut tests := clients
  for arg in args do
    if arg.startsWith "+" then
      let topic := (arg.drop 1).toString.toName
      unless topic.isAtomic && !topic.isAnonymous do throw <| IO.userError s!"Invalid topic: {arg}"
      families := (`Silmaril.SSA ++ topic) :: (`Silmaril.Proofs.SSA ++ topic) :: families
      order := order.push (`Silmaril.SSA ++ topic ++ `Thms)
    else
      let m := arg.toName
      if (`tests.ssa).isPrefixOf m then tests := tests.push m
      order := order.push m
  let forward ← check order tests families
  let backward ← check order.reverse tests families
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
