module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay the independent prophecy proofs, Neel Krishnaswami's
twelfth- and thirteenth-pass relations and the sequence clients, including privately imported bodies. -/

open Lean

private def clients := #[`tests.ssa.«lazy-prophecy».Clients, `tests.ssa.«lazy-prophecy».Example]
private def topics := [`Silmaril.SSA.LazyProphecy, `Silmaril.Proofs.SSA.LazyProphecy,
  `Silmaril.SSA.KrishnaswamiPoolLazyBack13, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13,
  `Silmaril.SSA.KrishnaswamiPoolLazyBack, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack]

private def owners (env visible : Environment) : IO Unit := do
  let ver := `SSA.V2a3fbcd1.SC.Pool
  let owner := fun (n m : Name) =>
    (env.getModuleIdx? m).isSome && env.getModuleIdxFor? n == env.getModuleIdx? m
  let defn := ver ++ `LzSt.boundApart
  unless visible.contains defn && owner defn `Silmaril.SSA.LazyProphecy.Defs do
    throw <| IO.userError s!"Missing predicate {defn}"
  for n in [ver ++ `Env.bound_eq_of_wait_empty, ver ++ `PrAt.of_sequence, ver ++ `back_inf_of_stable,
      `SSA.V35c1ddb8.SC.Pool.PrAt.of_moves, `SSA.V35c1ddb8.SC.Pool.PrAt.exists_iff] do
    let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
    let some thm := env.find? n | throw <| IO.userError s!"Missing {n}"
    let some impl := env.find? p | throw <| IO.userError s!"Missing {p}"
    unless owner n `Silmaril.SSA.LazyProphecy.Thms && owner p `Silmaril.Proofs.SSA.LazyProphecy.Sequence &&
        visible.contains n && !visible.contains p && thm.isTheorem && impl.isTheorem &&
        thm.type == impl.type && thm.levelParams == impl.levelParams &&
        (thm.value? true).map Expr.eta == some (mkConst p (impl.levelParams.map Level.param)) do
      throw <| IO.userError s!"Incorrect proof reference or owner for {n}"

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order : Array Name) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  owners env (← importModules imports {} (level := .exported))
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless clients.contains m.module || topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      -- Compiler-only implementations of the two generated constructor indices.
      if c.isUnsafe && [`SSA.V35c1ddb8.SC.Pool.LIx.ctorIdx._impl,
          `SSA.V35c1ddb8.SC.Pool.RIx.ctorIdx._impl].contains c.name then continue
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
        unless c.isTheorem && generated c.name do throw <| IO.userError s!"Repeated {c.name}"
        repeats := repeats.insert c.name
      seen := seen.insert c.name
  unless all.size == seen.size do throw <| IO.userError "Missing owners"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and checked {all.size} records, \
    including {repeats.size} identical generated repeats. Axioms {axs.toList}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[`Silmaril.SSA.LazyProphecy.Thms, `Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms,
    `Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms] ++ clients
  check order
  check order.reverse
