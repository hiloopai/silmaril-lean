module

import Lean
import Lean.Util.FoldConsts

/-!
# Check Neel Krishnaswami's SSA proof closure

Run with `lake env lean --run` after building the umbrella. See
`docs/ssa/guides/ssa-krishnaswami-9ba.md` for the topic count and module names.
-/

open Lean

/-- Start with all constants of the local modules. Use private data to
check bodies, including the proofs hidden by ordinary imports. -/
private def checkAxioms (env : Environment) (roots : Array ConstantInfo) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : NameHashSet := {}
  for c in roots do seen := seen.insert c.name
  while let some c := todo.back? do
    todo := todo.pop
    if c.isAxiom && !allowed.contains c.name then
      throw <| IO.userError s!"Unexpected transitive axiom {c.name}"
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then
        let some info := env.find? dep
          | throw <| IO.userError s!"Missing {dep} used by {c.name}"
        seen := seen.insert dep
        todo := todo.push info
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."

/-- The versions are ordered newest first. The first umbrella must import all of them. -/
public def main (args : List String) : IO Unit := do
  let count :: last :: earlier := args
    | throw <| IO.userError "Expected a topic count followed by one or more module names"
  let some expected := count.toNat?
    | throw <| IO.userError "Invalid topic count"
  let versions := (last :: earlier).map Name.mkSimple
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Silmaril.SSA ++ Name.mkSimple last ++ `Thms}] {}
    (level := .private)
  let mut roots : Array ConstantInfo := #[]
  let mut topics : NameHashSet := {}
  let mut modules : Nat := 0
  for v in versions do
    for tree in [`Silmaril.SSA, `Silmaril.Proofs.SSA] do
      let pre := tree ++ v
      let dir := System.FilePath.mk (pre.toString.replace "." "/")
      -- An umbrella that only exports names has no implementation directory.
      -- Imported modules in either tree must still have source files below.
      if tree == `Silmaril.SSA || (← dir.pathExists) then
        forEachModuleInDir dir fun suffix => do
          unless (env.getModuleIdx? (pre ++ suffix)).isSome do
            throw <| IO.userError s!"Missing import for {pre ++ suffix}"
      for m in env.header.modules, data in env.header.moduleData do
        unless pre.isPrefixOf m.module do continue
        unless m.importAll && m.hasData && data.isModule do
          throw <| IO.userError s!"Incomplete data for {m.module}"
        unless ← (modToFilePath "." m.module "lean").pathExists do
          throw <| IO.userError s!"Missing source for {m.module}"
        if tree == `Silmaril.SSA then
          for dep in data.imports do
            if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
              throw <| IO.userError s!"{m.module} exposes {dep.module}"
          -- Count an area/topic once, even when several revisions implement it.
          if let .str (.str (.str prefixName area) topic) "Thms" := m.module then
            if prefixName == pre && area != "Compatibility" then
              topics := topics.insert (.str (.str .anonymous area) topic)
          if let .str (.str (.str (.str prefixName "RA") "Atomic") topic) "Thms" := m.module then
            if prefixName == pre then topics := topics.insert (.str `RA.Atomic topic)
        modules := modules + 1
        roots := roots ++ data.constants
  unless topics.size == expected do throw <| IO.userError s!"Expected {expected} topics, found {topics.size}"
  checkAxioms env roots
  IO.println s!"Audited {roots.size} constants ({(roots.filter (·.isTheorem)).size} theorems) \
    in {modules} modules covering {topics.size} source topics."
