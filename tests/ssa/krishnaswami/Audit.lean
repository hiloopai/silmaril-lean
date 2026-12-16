module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Transitive axiom audit of Neel Krishnaswami's SSA development

From the repository root, build `+Silmaril.SSA.Krishnaswami.Thms` and run
`lake env lean -DwarningAsError=true tests/ssa/krishnaswami/Audit.lean`.
-/

open Lean

private meta def topic := `Silmaril.SSA.Krishnaswami
private meta def proofs := `Silmaril.Proofs.SSA.Krishnaswami
-- The standard list from policy.toml. No exceptions apply.
private meta def allowed := [`propext, `Classical.choice, `Quot.sound]

/-- Follow types and bodies, including opaque proofs and inductive constructors.
Sharing the visited set across roots avoids repeated walks through Mathlib. -/
private meta def visit (env : Environment) (root : ConstantInfo)
    (seen : NameHashSet) : IO NameHashSet := do
  let mut seen := seen.insert root.name
  let mut todo := #[root]
  while let some c := todo.back? do
    todo := todo.pop
    if c.isAxiom && !allowed.contains c.name then
      throw <| IO.userError s!"{root.name} transitively uses {c.name}"
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then
        let some info := env.find? dep
          | throw <| IO.userError s!"missing {dep}, used by {c.name}"
        seen := seen.insert dep
        todo := todo.push info
  return seen

run_cmd do
  -- Ordinary imports can hide proof bodies and entire implementation modules.
  let env ← importModules #[{module := topic ++ `Thms}] {} (level := .private)
  for pre in [topic, proofs] do
    let dir := pre.toString.replace "." "/"
    forEachModuleInDir dir fun suffix => do
      let name := pre ++ suffix
      unless (env.getModuleIdx? name).isSome do
        throwError "Umbrella omits {name}"
  let mut seen : NameHashSet := {}
  let mut modules : Nat := 0
  let mut headers : NameHashSet := {}
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless topic.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless data.isModule && m.importAll && m.hasData do
      throwError "Incomplete module data for {m.module}"
    unless ← (modToFilePath "." m.module "lean").pathExists do
      throwError "Missing source for {m.module}"
    modules := modules + 1
    if topic.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && proofs.isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
        if m.module == topic ++ `Thms && topic.isPrefixOf dep.module then
          unless dep.isExported && dep.module.getString! == "Thms" do
            throwError "Expected a public theorem header for {dep.module}"
          headers := headers.insert dep.module
    -- Select by owning module, even when a name is private or outside `SSA`.
    for c in data.constants do
      seen ← visit env c seen
      decls := decls + 1
      if c.isTheorem then thms := thms + 1
  if thms == 0 then throwError "No SSA theorems audited"
  unless headers.size == 495 do
    throwError "Expected the 495 topic imports of ssa-v2, found {headers.size}"
  logInfo m!"Audited {decls} constants ({thms} theorems) in {modules} modules. \
    Transitive axioms are {allowed.filter seen.contains}."
