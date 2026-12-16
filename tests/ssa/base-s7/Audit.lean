module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the whole imported SSA proof closure, following opaque bodies.
Adapted from `tests/ssa/sail-rav-scheduler/Audit.lean`. -/

open Lean

run_cmd do
  let roots := #[`Silmaril.SSA.BaseS7.Thms, `Silmaril.SSA.BaseS7.Commute.Thms]
  let env ← importModules (roots.map fun root => { module := root }) {} (level := .private)
  let topics := [`Silmaril.SSA.BaseS7, `Silmaril.Proofs.SSA.BaseS7]
  for topic in topics do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing {topic ++ suffix} from BaseS7 headers"
  let doc ← IO.FS.readFile "docs/projects/compilers/ssa-v2/comparisons/base-s7.md"
  for (tag, ind, count) in [("D", `SSA.Ref.Der, 123), ("H", `SSA.RuleCorrespondence.HeapRule, 14)] do
    let some (.inductInfo info) := env.find? ind | throwError "Missing {ind}"
    let mut remaining := info.ctors
    unless remaining.length == count do throwError "Changed constructor set for {ind}"
    for row in doc.splitOn "\n" do
      unless row.startsWith ("| " ++ tag ++ " |") do continue
      let cols := row.splitOn "|"
      unless cols.length == 7 do throwError "Malformed {tag} row"
      for col in cols.drop 2 |>.take 4 do
        if col.trimAscii.isEmpty then throwError "Empty cell for {tag}"
      let names := cols[2]!.trimAscii.toString.replace "`" ""
      for entry in names.splitOn " " do
        let n := ind ++ Name.mkSimple entry
        unless remaining.contains n do throwError "Unknown or repeated constructor {n}"
        remaining := remaining.erase n
    unless remaining.isEmpty do throwError "Missing {remaining}"
    logInfo m!"Indexed {count} constructors of {ind}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut total := 0
  let mut localCount := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Silmaril.SSA).isPrefixOf m.module || (`Silmaril.Proofs.SSA).isPrefixOf m.module do
      continue
    unless m.importAll && m.hasData do throwError "Incomplete data for {m.module}"
    total := total + data.constants.size
    if topics.any (·.isPrefixOf m.module) then
      localCount := localCount + data.constants.size
    for decl in data.constants do
      let mut todo := #[decl]
      while let some c := todo.back? do
        todo := todo.pop
        if c.isAxiom && !allowed.contains c.name then
          throwError "{decl.name} uses forbidden axiom {c.name}"
        for n in c.getUsedConstantsAsSet do
          if seen.contains n then continue
          let some dep := env.find? n | throwError "Missing dependency {n}"
          seen := seen.insert n
          todo := todo.push dep
  if localCount == 0 then throwError "Empty target"
  logInfo m!"Checked {localCount} BaseS7 entries among {total} SSA entries. \
    Axioms used: {allowed.filter seen.contains}"
