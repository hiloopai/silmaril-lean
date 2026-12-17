module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay Neel Krishnaswami's live and SC proofs, the earlier observers and the
independent comparison and clients, including privately imported bodies. -/

open Lean

private def clients := #[`tests.ssa.«unif-counting».Examples, `tests.ssa.«unif-counting».Clients,
  `tests.ssa.«liberal-join».Examples, `tests.ssa.«liberal-join».Clients,
  `tests.ssa.«standard-lazy-back».Clients, `tests.ssa.«lazy-back-start».Examples, `tests.ssa.«lazy-back-start».Clients,
  `tests.ssa.«lazy-back-ok».Examples, `tests.ssa.«lazy-back-ok».Clients,
  `tests.ssa.«lazy-inv».Clients, `tests.ssa.«lazy-inv».Examples,
  `tests.ssa.«lazy-back13».Clients, `tests.ssa.«lazy-back13».Examples,
  `tests.ssa.«lazy-back».Clients, `tests.ssa.«lazy-back».Examples,
  `tests.ssa.«lazy-seen».Clients, `tests.ssa.«lazy-seen».Examples]
private def topics := [`Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy,
  `Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy,
  `Silmaril.SSA.KrishnaswamiUnifCounting, `Silmaril.Proofs.SSA.KrishnaswamiUnifCounting,
  `Silmaril.SSA.KrishnaswamiLiberalJoin, `Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin,
  `Silmaril.SSA.StandardLazyBack, `Silmaril.Proofs.SSA.StandardLazyBack,
  `Silmaril.SSA.KrishnaswamiLazyBackStart, `Silmaril.Proofs.SSA.KrishnaswamiLazyBackStart,
  `Silmaril.SSA.KrishnaswamiLazyBackOk, `Silmaril.Proofs.SSA.KrishnaswamiLazyBackOk,
  `Silmaril.SSA.KrishnaswamiPoolLazyInv, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv,
  `Silmaril.SSA.KrishnaswamiPoolLazyBack13, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13,
  `Silmaril.SSA.KrishnaswamiPoolLazyBack, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack,
  `Silmaril.SSA.KrishnaswamiPoolLazySeen, `Silmaril.Proofs.SSA.KrishnaswamiPoolLazySeen]

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order : Array Name) : IO (NameHashSet × NameHashSet) := do
  let env ← importModules (order.map fun n => {module := n}) {} (level := .private)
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

  return (roots, seen)

private def equalNames (a b : NameHashSet) : Bool :=
  a.size == b.size && a.toList.all b.contains

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (roots, deps) ← check clients
  let (roots', deps') ← check clients.reverse
  unless equalNames roots roots' && equalNames deps deps' do
    throw <| IO.userError "Different proof closure in the reverse import order"
