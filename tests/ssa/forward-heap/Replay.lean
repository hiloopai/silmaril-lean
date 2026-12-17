module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Adapt the forward-s4 client replay to Neel Krishnaswami's two SC
product editions. Check private bodies in an empty kernel in both import
orders. See NOTICES/KrishnaswamiSSA. -/

open Lean

private def topics := [`Silmaril.SSA.KrishnaswamiForwardHeap, `Silmaril.Proofs.SSA.KrishnaswamiForwardHeap,
  `Silmaril.SSA.KrishnaswamiForwardStep, `Silmaril.Proofs.SSA.KrishnaswamiForwardStep]

-- As in the lazy-back-start replay, distinguish the nightly's native
-- constructor-index implementations from their safe logical definitions.
-- Even these two names are forbidden as dependencies of a proof root.
private def nativeIndices := [`SSA.V30ccd958.SC.Pool.FLx.ctorIdx._impl, `SSA.V30ccd958.SC.Pool.FRx.ctorIdx._impl]

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order tests : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let mut indices : NameHashSet := {}
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless tests.contains m.module || topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      if nativeIndices.contains c.name then
        unless c.isUnsafe && !indices.contains c.name &&
            m.module == `Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Defs do
          throw <| IO.userError s!"Unexpected compiler implementation {c.name}"
        indices := indices.insert c.name
      else roots := roots.insert c.name
  unless indices.size == 2 do throw <| IO.userError "Missing compiler implementations"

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
            ![`SSA.V15c66f83, `SSA.V0ec8184a, `SSA.V30ccd958].any (·.isPrefixOf c.name) do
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

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let tests := args.toArray.map String.toName
  unless tests.contains `tests.ssa.«forward-heap».Clients && tests.contains `tests.ssa.«forward-heap».Return do
    throw <| IO.userError "Missing heap clients"
  let order := #[`Silmaril.SSA.KrishnaswamiForwardHeap.Thms, `Silmaril.SSA.KrishnaswamiForwardStep.Thms,
    `Silmaril.SSA.KrishnaswamiFreeShown.Thms, `Silmaril.SSA.KrishnaswamiForwardGuard.Thms,
    `Silmaril.SSA.KrishnaswamiForwardChain.Thms, `Silmaril.SSA.KrishnaswamiForwardS4.Thms] ++ tests
  let forward ← check order tests
  let backward ← check order.reverse tests
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
