module

import Lean
import Lean.Util.FoldConsts

/-! Audit the §7.14 replay and refinement laws, including hidden proofs and generated constants. -/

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

/-- Visit the exact library and proof modules through the model and compatibility headers. -/
public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let api := `Silmaril.SSA.DeterministicThrough
  let impl := `Silmaril.Proofs.SSA.DeterministicThrough
  let stems := [`Base, `Clean, `Order, `Reservation, `Witness, `Inductive]
  let modules := [api ++ `Defs, api ++ `Thms, api ++ `Model.Thms, api ++ `Compatibility.Thms,
    `Silmaril.SSA.Refinement.DeterministicPools.Through.Thms,
    `Silmaril.Proofs.SSA.Refinement.DeterministicPools.Through] ++
    stems.flatMap fun k => [api ++ k ++ `Thms, impl ++ k]
  let imports : Array Import := #[{module := api ++ `Model.Thms}, {module := api ++ `Compatibility.Thms}]
  let env ← importModules imports {} (level := .private)
  let mut roots : Array ConstantInfo := #[]
  for name in modules do
    let some i := env.getModuleIdx? name | throw <| IO.userError s!"Missing {name}"
    let m := env.header.modules[i.toNat]!
    let data := env.header.moduleData[i.toNat]!
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete data for {name}"
    roots := roots ++ data.constants
  checkAxioms env roots
  IO.println s!"Audited {roots.size} constants ({(roots.filter (·.isTheorem)).size} theorems) \
    in {modules.length} modules."
