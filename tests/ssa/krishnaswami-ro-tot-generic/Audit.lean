module

import Lean

/-!
# Audit the generic total read-only calculus

Follow both the public declarations of **Neel Krishnaswami** and their private proofs.
The forwarding and dependency checks adapt `tests/ssa/krishnaswami/EqEffectAudit.lean`.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiRoTot.Generic
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiRoTot.Generic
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
  let mut todo := #[]
  let mut mods := 0
  for pre in trees do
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
        unless generated c.name && !aux c.name && c.isTheorem && ref.isTheorem do
          throw <| IO.userError s!"Duplicate {c.name} including {m.module}"
        repeated := repeated + 1
      owners := owners.insert c.name
  IO.println s!"{mods} modules, {count} local constants, {owners.size} Silmaril dependencies including roots."
  IO.println s!"{repeated} repeated generated theorem occurrences."
  IO.println s!"Transitive axioms: {allowed.filter seen.contains}"

private def checkPort (env visible : Environment) : IO Unit := do
  let mut wanted : NameHashSet := {}
  for line in ← IO.FS.lines "tests/ssa/krishnaswami-ro-tot-generic/names.tsv" do
    let [src, dst] := line.splitOn "\t" | throw <| IO.userError "Expected two name columns"
    let n := dst.toName
    unless (`SSA).isPrefixOf src.toName && n == src.toName.replacePrefix `SSA version &&
        !wanted.contains n do
      throw <| IO.userError s!"Invalid name mapping for {src}"
    wanted := wanted.insert n
  unless wanted.size == 881 do throw <| IO.userError "Incomplete source table"
  for n in [`CRule.ofPrevious, `CDerOn.ofPrevious, `CDerOn.toPrevious,
      `CDerOn.iff_previous, `CDer.ofPrevious] do
    wanted := wanted.insert (version ++ `Ref ++ n)
  let mut seen : NameHashSet := {}
  let mut forwards := 0
  for m in env.header.modules, d in env.header.moduleData do
    for c in d.constants do
      let n := c.name
      if wanted.contains n then
        unless api.isPrefixOf m.module && !seen.contains n && visible.contains n do
          throw <| IO.userError s!"Wrong owner or visibility for {n} in {m.module}"
        seen := seen.insert n
      if impl.isPrefixOf m.module && !isPrivateName n && !generated n then
        let head := (n.toString.replace ".proof_" ".").toName
        let some h := env.find? head | throw <| IO.userError s!"Missing header for {n}"
        let target := mkConst n (h.levelParams.map mkLevelParam)
        unless api.isPrefixOf (owner env head) && implementation head == n &&
            c.isTheorem && h.isTheorem && h.type == c.type &&
            (h.value? true).any (forwardsTo target 0) do
          throw <| IO.userError s!"Bad forwarder for {n}"
        forwards := forwards + 1
  unless seen.size == wanted.size do throw <| IO.userError "Missing a public declaration"
  IO.println s!"{seen.size} unique public owners and {forwards} checked proof forwarders."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := api ++ `Thms}]
  let env ← importModules imports {} (level := .private)
  checkPort env (← importModules imports {} (level := .exported))
  closure env [api, impl]
