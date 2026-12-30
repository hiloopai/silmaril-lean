module

import Lean.Elab.Command
import Lean.Util.FoldConsts
meta import Lean.Elab.Command

open Lean

/-! Traverse the actual declaration bodies, including private imports. Build the target from
its pinned source before running this audit. -/

-- Bound concurrent proof walks; stripe each frontier so large generated proofs
-- in adjacent declarations don't all land in the same task.
private abbrev lanes := 4
private abbrev Names := Std.HashSet Name

private def scan (env : Environment) (batch : Array Name) (lane : Nat) :
    Except String (Names × Names) := do
  let mut axioms : Names := {}
  let mut deps : NameHashSet := {}
  for h : i in [lane:batch.size:lanes] do
    let name := batch[i]
    let some info := env.find? name
      | throw s!"Declaration body audit could not resolve {name}"
    if let .axiomInfo _ := info then
      axioms := axioms.insert name
    -- For declarations with bodies, getUsedConstantsAsSet builds and unions
    -- two ordered sets. Insert the same type and body references straight
    -- into the lane set. Keep Lean’s special cases for bodyless declarations.
    if let some value := info.value? (allowOpaque := true) then
      for dep in info.type.getUsedConstants do deps := deps.insert dep
      for dep in value.getUsedConstants do deps := deps.insert dep
    else
      for dep in info.getUsedConstantsAsSet do deps := deps.insert dep
    if let .recInfo recursor := info then
      for rule in recursor.rules do
        for dep in rule.rhs.getUsedConstants do deps := deps.insert dep
  return (axioms, deps)

private def audit (target : Name) (modulePrefixes : Array Name) : IO Unit := do
  let env ← importModules #[{ module := target }] {} (trustLevel := 0)
  let owned (name : Name) := modulePrefixes.any (·.isPrefixOf name)
  let imports := env.allImportedModuleNames
  -- Select modules before visiting declarations. Use their full imported
  -- names, including private and generated ones, not a namespace filter.
  let mut decls := #[]
  for h : i in [:imports.size] do
    let owner := imports[i]
    unless owned owner do continue
    let some data := env.header.moduleData[i]?
      | throw <| IO.userError s!"Missing module data for {owner}"
    for name in data.constNames do
      let some idx := env.getModuleIdxFor? name
        | throw <| IO.userError s!"Missing declaration {name}"
      -- A shared name may occur in several modules; count only its owner.
      if idx.toNat == i then decls := decls.push name
  for modulePrefix in modulePrefixes do
    unless imports.any (modulePrefix.isPrefixOf ·) do
      throw <| IO.userError s!"No imported modules found for {modulePrefix}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Names := {}
  -- Mark names when queued. Workers only read the current frontier; the
  -- coordinator alone admits unseen dependencies to the next one.
  let mut seen := Std.HashSet.ofArray decls
  let mut pending := decls
  while !pending.isEmpty do
    let tasks := (Array.range (min lanes pending.size)).map fun lane =>
      Task.spawn fun _ => scan env pending lane
    pending := #[]
    for task in tasks do
      let (found, deps) ← IO.ofExcept task.get
      axioms := axioms ∪ found
      for dep in deps do
        if seen.contains dep then continue
        seen := seen.insert dep
        pending := pending.push dep
  let bad := axioms.toArray.filter fun name => !allowed.contains name
  unless bad.isEmpty do
    throw <| IO.userError s!"Unexpected axioms: {bad.toList}"
  let privateCount := decls.countP fun name => isPrivateName name
  let moduleCount := imports.countP owned
  IO.println s!"Audited {decls.size} declarations ({privateCount} private) in {moduleCount} modules via private olean bodies."
  IO.println s!"Axioms: {axioms.toArray.toList}"

#eval audit `Silmaril.Automata.CA.Life.Universality.Thms
  #[`LeanTheory, `Silmaril.Automata.CA, `Silmaril.Proofs.Automata.CA]
