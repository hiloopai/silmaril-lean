module

import Lean
import Lean.Util.FoldConsts

/-! Check the public owners, import boundaries and transitive axioms
of the script-offer proofs in Neel Krishnaswami's pool semantics. -/

open Lean

private def root := `Silmaril.SSA.ScriptOffers
private def bodies := `Silmaril.Proofs.SSA.ScriptOffers
private def generic := `SSA.ScriptOffers
private def standard := `SSA.Designated.SC.Std.ScriptOffers

private def groups : List (Name × Name × List Name) := [
  (generic, `Defs, [`Trace, `mapLabel, `project]),
  (generic, `Trace.Thms, [`Trace.reach, `record, `record_within]),
  (generic, `Project.Thms, [`project_pass, `Trace.project]),
  (standard, `Batch.Defs, [`shadow, `observer, `Batch, `Batch.script, `Batch.feedback, `Batch.delayed,
    `Batch.exposed, `Batch.query]),
  (standard, `Batch.Thms, [`batch_support, `observer_named, `observer_start, `extract]),
  (standard, `Contact.Thms, [`Batch.contact, `Batch.unique]),
  (standard, `Backing.Thms, [`Batch.next, `Batch.return_side, `Batch.offered, `Batch.reading]),
  (standard, `Visibility.Thms, [`Batch.exposed_of_input, `Batch.supported, `Batch.visible, `Batch.exposed_iff]),
  (standard, `Suffix.Thms, [`reply_names, `synchronized, `suffix]),
  (standard, `Landing.Thms, [`landing_known, `reattach, `landing_child]),
  (standard, `Continue.Thms, [`Batch.cut]),
  (standard, `Delayed.Thms, [`extract_delayed]),
  (standard, `Plan.Defs, [`Pending, `Contacts]),
  (standard, `Plan.Thms, [`contacts_of_late, `Batch.exposed_of_support, `contacts_of_support,
    `Batch.advance, `Contacts.plan]),
  (standard, `Equation.Thms, [`Contacts.same_image, `equation, `equation_of_support])
]

/-- New headers naming existing proofs in their own topics. -/
private def adapters : List (Name × Name × Name) := [
  (`SSA.PoolScripts.infinite_sequence, `Silmaril.SSA.PoolScripts.Sequence.Thms,
    `Silmaril.Proofs.SSA.PoolScripts.Sequence),
  (`SSA.Pool.UniformSwap.Contact.RunSquare.ready, `Silmaril.SSA.Refinement.UniformSwap.Contact.Round.Thms,
    `Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Round),
  (`SSA.Designated.Ref.RunLimit.Square.onStarts, `Silmaril.SSA.LocalDivergence.Runs.Uniformity.Restriction.Thms,
    `Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity)
]

private def checkNames (env : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  for (prefixName, file, names) in groups do
    for n in names do expected := expected.insert (prefixName ++ n) (root ++ file)
  for (n, m, _) in adapters do expected := expected.insert n m
  for n in [`Script, `Visible, `Pass, `Play] do
    expected := expected.insert (`SSA.PoolScripts ++ n) `Silmaril.SSA.PoolScripts.Defs
  for n in [`Site, `Entry, `Query, `Reply, `Reading, `Cut, `Plan] do
    expected := expected.insert (`SSA.Designated.SC.Std.ScriptLimit ++ n)
      `Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
  for n in [`Query.reply, `Cut.land, `Plan.infs, `PlansAt.equation] do
    expected := expected.insert (`SSA.Designated.SC.Std.ScriptLimit ++ n)
      `Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Thms
  expected := expected.insert `SSA.SC.Pool.Infs.within `Silmaril.SSA.KrishnaswamiRenameRun.Thread.PoolRenameRun.Thms
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name && (env.find? c.name).isSome do
          throw <| IO.userError s!"Unexpected owner or visibility for {c.name}"
        seen := seen.insert c.name
  for (n, _) in expected do
    unless seen.contains n do throw <| IO.userError s!"Missing public declaration {n}"
  IO.println s!"Checked {seen.size} unique public owners."

private def audit (env : Environment) : IO Unit := do
  let mut todo := #[]
  let mut modules := 0
  let mut count := 0
  for m in env.header.modules, data in env.header.moduleData do
    let adapter := adapters.find? (fun (_, header, _) => header == m.module)
    unless root.isPrefixOf m.module || bodies.isPrefixOf m.module || adapter.isSome do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    modules := modules + 1
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module then
        let own := match adapter with
          | some (_, _, proofModule) => dep.module == proofModule
          | none => bodies.isPrefixOf dep.module
        unless own && !dep.isExported do throw <| IO.userError s!"Unexpected proof import {dep.module}"
    for c in data.constants do
      count := count + 1
      if c.isAxiom then throw <| IO.userError s!"Local axiom {c.name}"
      todo := todo.push c.name
      for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  unless modules == 31 do throw <| IO.userError s!"Unexpected topic module count {modules}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  IO.println s!"Checked {count} constants in {modules} modules and {seen.size} transitive names."
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := root ++ `Thms }]
  checkNames (← importModules imports {} (level := .exported))
  audit (← importModules imports {} (level := .private))
