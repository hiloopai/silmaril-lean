module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay both editions of Neel Krishnaswami’s thread cases and the
independent Silmaril clients. Compare every active copy and its owner. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiForwardThreads
private def clients := #[`tests.ssa.«forward-threads».Thread, `tests.ssa.«forward-threads».PrivateSlots,
  `tests.ssa.«forward-threads».Boundary, `tests.ssa.«forward-threads».Occupied]
private def topics := [root, `Silmaril.Proofs.SSA.KrishnaswamiForwardThreads]

private def generated (n : Name) : Bool :=
  let k := n.getString!
  k == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
    k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome

private def check (order tests : Array Name) (families : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)

  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless tests.contains m.module || families.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing private data in {m.module}"
    for c in data.constants do
      roots := roots.insert c.name

  for (test, version, names) in [
      (clients[0]!, `SSA.V13afee2b, [`threadMoves]),
      (clients[1]!, `SSA.V3d458426, [`threadMoves]),
      (clients[2]!, `SSA.V3d458426, [`state_iff, `stepThenMove, `runningException]),
      (clients[3]!, `SSA.V3d458426, [`relatedEntry, `occupiedBoth])] do
    for n in names do
      unless roots.toList.any (fun r => privateToUserName r == version ++ `SC.Pool.ForwardClients ++ n &&
          env.getModuleIdxFor? r == env.getModuleIdx? test) do
        throw <| IO.userError s!"Missing client {test}: {n}"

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
            !(`SSA.V13afee2b).isPrefixOf c.name && !(`SSA.V3d458426).isPrefixOf c.name do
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
  let order := args.toArray.map String.toName ++ #[root ++ `Thread.Thms,
     root ++ `PrivateSlots.Thms, root ++ `Thms] ++ clients
  let families := topics
  let tests := clients
  let forward ← check order tests families
  let backward ← check order.reverse tests families
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
