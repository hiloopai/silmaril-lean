module

import Lean
import Lean.Util.FoldConsts

/-!
Check the declaration owners after combining Neel Krishnaswami's
forward, merge and partial equivariance modules. Follow private proofs.
Compare repeated declarations with the copy Lean actually uses.
-/

open Lean

private def previous := `Silmaril.SSA.Krishnaswami710257e1.Thms
private def joint := `Silmaril.SSA.KrishnaswamiEacde6ef.Thms

private def probe := `Silmaril.SSA.Krishnaswami4e6bef02.Thms
private def detach := `Silmaril.SSA.GuardedLiberalJoin.Detach.Thms
private def split := `Silmaril.SSA.KrishnaswamiF590ad4c.Thms

private def importsOf (env : Environment) (root : Name) : IO NameHashSet := do
  let mut mods : NameHashSet := {}
  let mut todo := #[root]
  while let some m := todo.back? do
    todo := todo.pop
    if mods.contains m then continue
    mods := mods.insert m
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    for dep in env.header.moduleData[i.toNat]!.imports do
      todo := todo.push dep.module
  return mods

private def reachable (env : Environment) (roots : Array Name) : IO NameHashSet := do
  let mut active : NameHashSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if active.contains n then continue
    active := active.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    for dep in c.getUsedConstantsAsSet do
      if !active.contains dep then todo := todo.push dep
    if let .inductInfo v := c then
      for dep in v.all ++ v.ctors do todo := todo.push dep
    if let .recInfo v := c then
      for dep in v.all do todo := todo.push dep
      for r in v.rules do
        for dep in r.rhs.getUsedConstantsAsSet do todo := todo.push dep
  return active

private def equation (n : Name) : Bool :=
  let k := n.getString!
  k == "eq_def" || ["eq_", "congr_eq_"].any fun p =>
    k.startsWith p && (k.drop p.length).toString.toNat?.isSome

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner of {n}"
  return env.header.moduleNames[i.toNat]!

/-- Compare the effective public records, including generated names. Checking the
module list alone would miss a different selection among repeated names. -/
private def preserved (inputs : Array Import) : IO Unit := do
  let old ← importModules #[{module := probe}] {} (level := .exported)
  let new ← importModules inputs {} (level := .exported)
  let mut files := 0
  let mut names : NameHashSet := {}
  for m in old.header.modules, data in old.header.moduleData do
    unless m.module.getRoot == `Silmaril && m.isExported && m.hasData do continue
    let some i := new.getModuleIdx? m.module | throw <| IO.userError s!"Missing {m.module}"
    let target := new.header.modules[i.toNat]!
    unless target.isExported && target.hasData do throw <| IO.userError s!"Hidden {m.module}"
    files := files + 1
    for c in data.constants do
      if names.contains c.name then continue
      let some prior := old.find? c.name | throw <| IO.userError s!"Missing {c.name}"
      unless new.find? c.name == some prior && (← owner old c.name) == (← owner new c.name) do
        throw <| IO.userError s!"Changed earlier export or owner: {c.name}"
      names := names.insert c.name
  unless files == 5055 && names.size == 80677 do
    throw <| IO.userError "Changed public inventory of the probe edition"
  IO.println s!"Preserved {names.size} public names in {files} earlier modules."

/-- Compare *every* copy, even when the active proof imports an older
declaration indirectly. Report the older equations with differing proofs
only if the new declarations use none of them. -/
private def audit (env : Environment) (report : Bool) : IO Unit := do
  let older ← importsOf env previous
  let mut roots := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if m.module.getRoot != `Silmaril || older.contains m.module then continue
    unless m.hasData && m.importAll do throw <| IO.userError s!"Missing bodies for {m.module}"
    roots := roots ++ data.constants.map (·.name)
  let probes := (env.getModuleIdx? probe).isSome
  let active ← reachable env roots
  let mut seen : NameHashSet := {}
  let mut first : NameMap (Name × ConstantInfo) := {}
  let mut repeated := 0
  let mut inactive : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let used := active.contains c.name
      unless used || m.module.getRoot == `Silmaril do continue
      let some i := env.getModuleIdxFor? c.name | throw <| IO.userError s!"No owner of {c.name}"
      let owner := env.header.moduleNames[i.toNat]!
      if used && owner == m.module then
        if seen.contains c.name then throw <| IO.userError s!"Repeated {c.name} in {owner}"
        seen := seen.insert c.name
      -- The reported owner and the selected copy can come from different modules.
      -- Compare all module records before consulting the selected constant.
      let some (origin, prior) := first.find? c.name
        | first := first.insert c.name (m.module, c)
          continue
      if c == prior then
        if used then repeated := repeated + 1
        continue
      unless !used && older.contains m.module && older.contains origin &&
          equation c.name && c.isTheorem && prior.isTheorem &&
          c.levelParams == prior.levelParams && c.type == prior.type do
        throw <| IO.userError s!"Conflicting copies of {c.name} in {origin} and {m.module}"
      if report then IO.println s!"{c.name}\t{origin}\t{m.module}"
      inactive := inactive.insert c.name
  for n in active.toList do
    let some (_, c) := first.find? n | throw <| IO.userError s!"No record for {n}"
    unless env.find? n == some c do throw <| IO.userError s!"Different effective declaration {n}"
  unless seen.size == active.size do throw <| IO.userError "Missing owners"
  let expected :=
    if (env.getModuleIdx? split).isSome then (7710, 16542, 4092, 96)
    else if probes then (1916, 12738, 2320, 96) else (685, 10791, 1547, 96)
  let observed := (roots.size, active.size, repeated, inactive.size)
  unless observed == expected do
    throw <| IO.userError s!"Ownership inventory changed: {observed}, expected {expected}"
  IO.println s!"Checked {active.size} active names from {roots.size} entries, {repeated} identical repeats."
  IO.println s!"Different proofs of {inactive.size} earlier, unused equation names."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let report := args.getLast? == some "--details"
  let order ← match (if report then args.dropLast else args) with
    | ["forward"] => pure #[joint]
    | ["reverse"] => pure #[`Silmaril.SSA.KrishnaswamiPEKnown.Thms,
        `Silmaril.SSA.KrishnaswamiLiberalSound.Thms,
        `Silmaril.SSA.KrishnaswamiUnifForward.Thms, joint]
    | ["probes-forward"] => pure #[probe, detach]
    | ["probes-reverse"] => pure #[detach, `Silmaril.SSA.KrishnaswamiForwardGuard.Thms,
        `Silmaril.SSA.KrishnaswamiPEProved.Thms, `Silmaril.SSA.KrishnaswamiForwardChain.Thms,
        `Silmaril.SSA.KrishnaswamiForwardS4.Thms, `Silmaril.SSA.KrishnaswamiPEKnown.Thms,
        `Silmaril.SSA.KrishnaswamiLiberalSound.Thms, `Silmaril.SSA.KrishnaswamiUnifForward.Thms, probe]
    | "split" :: roots => pure (roots.toArray.map String.toName)
    | _ => throw <| IO.userError "Unknown owner audit"
  let inputs := order.map fun m => ({ module := m } : Import)
  if args.head? == some "split" then
    unless order.contains split do throw <| IO.userError "Missing split edition"
    preserved inputs
  let env ← importModules inputs {} (level := .private)
  audit env report
