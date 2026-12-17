module

import Lean

/-!
# Audit the SC applications of the total read-only calculus

Follow both the public declarations of **Neel Krishnaswami** and their private proofs.
The forwarding and dependency checks adapt `tests/ssa/krishnaswami-ro-tot-generic/Audit.lean`.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiRoTot.SC
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC
private def version := `SSA.V029ee33c

private def aux : Name → Bool
  | .str _ s => s.startsWith "_proof_" || s.startsWith "match_"
  | _ => false

private def implementation (n : Name) :=
  n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owner (env : Environment) (n : Name) : Name :=
  env.header.modules[(env.getModuleIdxFor? n).get!.toNat]!.module

-- Equations and congruence lemmas for imported functions are generated
-- on demand, possibly in several modules. They are not new API names.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ s => aux n || s == "eq_def" || s == "congr_simp" ||
      (s.startsWith "eq_" && (s.drop 3).toString.toNat?.isSome) ||
      (s.startsWith "congr_eq_" && (s.drop 9).toString.toNat?.isSome)
  | _ => false

-- Several headers eta-expand an implicit function argument.
private def forwardsTo (target : Expr) (arity : Nat) : Expr → Bool
  | .lam _ _ body _ => forwardsTo target (arity + 1) body
  | body => Id.run do
      if body.getAppFn != target || body.getAppNumArgs != arity then return false
      for arg in body.getAppArgs, i in [:arity] do
        if arg.eta != .bvar (arity - i - 1) then return false
      return true

-- Include private implementations, generated declarations, and the actual
-- declarations used transitively. An environment lookup alone cannot detect
-- multiple definitions of the same name in separately compiled modules.
private def closure (env : Environment) (trees : List Name) : IO Unit := do
  let mut own : NameHashSet := {}
  let mut todo := #[]
  let mut mods := 0
  for pre in [api, impl] do
    forEachModuleInDir (pre.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (pre ++ suffix)).isSome do
        throw <| IO.userError s!"Unreached file {pre ++ suffix}"
  for m in env.header.modules, data in env.header.moduleData do
    unless trees.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (dep.isExported || !impl.isPrefixOf dep.module) then
        throw <| IO.userError s!"Unexpected proof import in {m.module}"
    mods := mods + 1
    for c in data.constants do
      unless (version.isPrefixOf c.name || (`SSA.V8d3c3398).isPrefixOf c.name ||
        isPrivateName c.name) && !own.contains c.name do
        throw <| IO.userError s!"Invalid local owner {c.name} in {m.module}"
      own := own.insert c.name
    todo := todo ++ data.constants
  let count := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some c := todo.back? do
    todo := todo.pop
    if seen.contains c.name then continue
    seen := seen.insert c.name
    if c.isUnsafe && c.isTheorem then throw <| IO.userError s!"Unsafe theorem {c.name}"
    if c.isAxiom && !allowed.contains c.name then
      throw <| IO.userError s!"Unapproved axiom {c.name}"
    let mut uses := c.getUsedConstantsAsSet
    if let .inductInfo i := c then
      for k in i.ctors do uses := uses.insert k
    for n in uses do
      unless seen.contains n do
        let some d := env.find? n | throw <| IO.userError s!"Missing {n}"
        todo := todo.push d
  let mut repeated := 0
  let mut owners : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Silmaril).isPrefixOf m.module do continue
    for c in data.constants do
      unless seen.contains c.name do continue
      let ref := (env.find? c.name).get!
      unless ref.type == c.type do throw <| IO.userError s!"Conflicting types of {c.name}"
      if owners.contains c.name then
        unless !own.contains c.name && generated c.name && !aux c.name && c.isTheorem && ref.isTheorem do
          throw <| IO.userError s!"Duplicate {c.name} including {m.module}"
        repeated := repeated + 1
      owners := owners.insert c.name
  IO.println s!"{mods} modules, {count} local constants, {owners.size} Silmaril dependencies including roots."
  IO.println s!"{repeated} repeated generated theorem occurrences."
  IO.println s!"Transitive axioms: {allowed.filter seen.contains}"

private def checkPort (env visible : Environment) : IO Unit := do
  let lines ← IO.FS.lines "tests/ssa/ro-tot-sc/names.tsv"
  let mut wanted : NameHashSet := {}
  let mut forwards := 0
  let mut aliases := 0
  for line in lines.extract 1 lines.size do
    let [pin, mod, src, dst, role] := line.splitOn "\t"
      | throw <| IO.userError "Invalid inventory row"
    let v := ("SSA.V" ++ pin).toName
    let n := dst.toName
    unless n == src.toName.replacePrefix `SSA v && !wanted.contains n &&
        visible.contains n && owner env n == api ++ mod.toName do
      throw <| IO.userError s!"Invalid mapping, owner or visibility for {n}"
    wanted := wanted.insert n
    let h := (env.find? n).get!
    let p := if role == "alias" then (src.dropEnd 4).toString.toName.replacePrefix `SSA version
      else implementation n
    if role == "alias" || env.contains p then
      let some c := env.find? p | throw <| IO.userError s!"Missing {p}"
      let target := mkConst p (h.levelParams.map mkLevelParam)
      unless c.isTheorem && h.isTheorem && h.type == c.type &&
          (h.value? true).any (forwardsTo target 0) do
        throw <| IO.userError s!"Wrong forwarding for {n}"
      if role == "alias" then
        aliases := aliases + 1
      else
        unless !visible.contains p && owner env p == impl ++ mod.toName.getPrefix do
          throw <| IO.userError s!"Incorrect implementation module for {p}"
        forwards := forwards + 1
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || impl.isPrefixOf m.module do continue
    for c in data.constants do
      if isPrivateName c.name || generated c.name then continue
      let h := if impl.isPrefixOf m.module then (c.name.toString.replace ".proof_" ".").toName
        else c.name
      unless wanted.contains h do throw <| IO.userError s!"Unmapped {c.name}"
  unless wanted.size == 272 && aliases == 13 && forwards == 103 do
    throw <| IO.userError "Incomplete inventory"
  IO.println s!"{wanted.size} public owners, {forwards} proof forwarders, {aliases} aliases."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args == [] || args == ["Client"] do throw <| IO.userError "Expected no argument or Client"
  let clients := args.map String.toName
  let imports : Array Import := ((api ++ `Thms) :: clients).toArray.map fun n => {module := n}
  let env ← importModules imports {} (level := .private)
  checkPort env (← importModules imports {} (level := .exported))
  closure env ([api, impl] ++ clients)
