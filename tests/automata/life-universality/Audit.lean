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
  let mut deps : Names := {}
  for h : i in [lane:batch.size:lanes] do
    let name := batch[i]
    let some info := env.find? name
      | throw s!"Declaration body audit could not resolve {name}"
    if let .axiomInfo _ := info then
      axioms := axioms.insert name
    deps := deps.insertMany info.getUsedConstantsAsSet
    if let .recInfo recursor := info then
      for rule in recursor.rules do
        deps := deps.insertMany rule.rhs.getUsedConstants
  return (axioms, deps)

private def audit (target : Name) (modulePrefixes : Array Name) : IO Unit := do
  let env ← importModules #[{ module := target }] {} (trustLevel := 0)
  let owned (name : Name) := modulePrefixes.any (·.isPrefixOf name)
  let imports := env.allImportedModuleNames
  let decls := env.constants.toList.filterMap fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => if owned imports[idx.toNat]! then some name else none
    | none => none
  for modulePrefix in modulePrefixes do
    unless imports.any (modulePrefix.isPrefixOf ·) do
      throw <| IO.userError s!"No imported modules found for {modulePrefix}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Names := {}
  -- Mark names when queued. Workers only read the current frontier; the
  -- coordinator alone admits unseen dependencies to the next one.
  let mut seen := Std.HashSet.ofList decls
  let mut pending := decls.toArray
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
  IO.println s!"Audited {decls.length} declarations ({privateCount} private) in {moduleCount} modules via private olean bodies."
  IO.println s!"Axioms: {axioms.toArray.toList}"

#eval audit `Silmaril.Automata.CA.Life.Universality.Thms
  #[`LeanTheory, `Silmaril.Automata.CA, `Silmaril.Proofs.Automata.CA]
