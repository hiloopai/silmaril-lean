module

import Lean
import Lean.Util.FoldConsts

/-! Check all public first owners of the three increments by Neel Krishnaswami. -/
open Lean

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {n}"
  return env.header.moduleNames[i.toNat]!

private def user (n : Name) := (privateToUserName? n).getD n

-- A lemma about an imported declaration can be generated independently in
-- several modules. Require identical types and bodies for *every* copy.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ leaf => leaf == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun p =>
      leaf.startsWith p && (leaf.drop p.length).toString.toNat?.isSome
  | _ => false

private def topics := [`Silmaril.SSA.KrishnaswamiFwdEnvRest,
  `Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest, `Silmaril.SSA.KrishnaswamiForwardNames,
  `Silmaril.Proofs.SSA.KrishnaswamiForwardNames, `tests.ssa]

private def isNew (m : Name) := topics.any (·.isPrefixOf m)

private def owners (env : Environment) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut used : NameHashSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let c ← get env n
    if c.isAxiom && !allowed.contains n then
      throw <| IO.userError s!"Unapproved axiom {n}"
    match c with
    | .inductInfo a => todo := todo ++ a.ctors.toArray ++ a.all.toArray
    | .recInfo a =>
      for rule in a.rules do
        todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
    for d in c.getUsedConstantsAsSet do
      if !used.contains d then todo := todo.push d
  let mut seen : NameHashSet := {}
  let mut conflicts := 0
  let mut repeated : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let n := c.name
      unless used.contains n do continue
      if (← owner env n) != m.module then
        unless (!isNew (← owner env n) || isNew m.module) &&
            ![`SSA.Vf0941925, `SSA.V086d6bf5, `SSA.V96c4f21a].any (·.isPrefixOf (user n)) &&
            generated n && c.isTheorem && (← get env n) == c do
          IO.println s!"Conflicting owner for {n} in {m.module} and {← owner env n}"
          conflicts := conflicts + 1
        repeated := repeated.insert n
      else
        if seen.contains n then throw <| IO.userError s!"Repeated declaration {n}"
        seen := seen.insert n
  unless seen.size == used.size do throw <| IO.userError "Incomplete dependency data"
  unless conflicts == 0 do throw <| IO.userError s!"{conflicts} conflicting records"
  IO.println s!"Transitive axioms are {allowed.filter used.contains}."
  IO.println s!"Verified {used.size} owners, including {repeated.size} identical generated lemmas."

private def records (env : Environment) (mods : List Name) : Array ConstantInfo := Id.run do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if mods.any (·.isPrefixOf m.module) then cs := cs ++ data.constants
  return cs

private def heading (pin : String) :=
  if pin == "f0941925" then `Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread else
  if pin == "086d6bf5" then `Silmaril.SSA.KrishnaswamiForwardNames.Thread else
    `Silmaril.SSA.KrishnaswamiForwardNames.StandIns

private def ty (e : Expr) := e.replace fun t => match t with
  | .const `SSA.Vf0941925.SC.Pool.proof_ftf_backTbl_update_at.match_1 us =>
    some (mkConst `SSA.Vf0941925.SC.Pool.ftf_backTbl_update_at.match_1 us)
  | _ => none

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [order, folder, list] := args | throw <| IO.userError "Expected order, tables, headers"
  let env ← importModules #[{module := order.toName}] {} (level := .private)
  let mods := (← IO.FS.lines list).map String.toName
  let exp ← importModules (mods.map fun n => ({module := n} : Import)) {} (level := .exported)
  let mut names : NameHashSet := {}
  let mut prior : NameMap Name := {}
  for path in ["forward-heap-0ec8184a", "forward-heap-30ccd958", "stage-invariant"] do
    for row in (← IO.FS.lines ("docs/ssa/ssa-v2/" ++ path ++ "-names.tsv")).toList.drop 1 do
      let [_, src, dst, _] := row.splitOn "\t" | throw <| IO.userError row
      prior := prior.insert src.toName dst.toName
  for (pin, count) in [("f0941925",38),("086d6bf5",165),("96c4f21a",161)] do
    let rows ← IO.FS.lines (folder ++ "/" ++ pin ++ ".tsv")
    unless rows.size == count+1 do throw <| IO.userError "Incomplete public map"
    let scope := `SSA ++ Name.mkSimple ("V" ++ pin) ++ `SC.Pool
    let mut checked := 0
    for row in rows.toList.drop 1 do
      let [stem, src, publicName, kind] := row.splitOn "\t" | throw <| IO.userError row
      let n := publicName.toName
      let file := heading pin ++ stem.toName
      let api := file ++ if kind == "theorem" then `Thms else `Defs
      let c ← get env n
      if let some prev := prior.find? src.toName then
        let old ← get env prev
        if c.type == old.type && (c.isTheorem || (c.isDefinition && c.value? true == old.value? true)) then
          throw <| IO.userError s!"Repeated declaration {prev} and {n}"
      prior := prior.insert src.toName n
      let ok := match kind with
        | "def" | "abbrev" | "helper" => c.isDefinition
        | "projection" | "theorem" => c.isTheorem
        | "structure" => c.isInductive
        | "ctor" => c.isCtor
        | "rec" => if let .recInfo _ := c then true else false
        | _ => false
      unless ok && src.toName.replacePrefix `SSA.SC.Pool scope == n && !names.contains n &&
          (← owner env n) == api && exp.contains n do throw <| IO.userError s!"Bad public owner {n}"
      if kind == "theorem" then
        let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
        let body ← get env p
        let hidden := file.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA
        unless (← owner env p) == hidden && !exp.contains p && body.isTheorem &&
            c.levelParams == body.levelParams && c.type == ty body.type &&
            (c.value? true).map Expr.eta == some (mkConst p (c.levelParams.map mkLevelParam)) do
          throw <| IO.userError s!"Bad forwarding proof {p}"
      checked := checked+1
      names := names.insert n
    IO.println s!"{order} {pin} verified {checked}/{count} new rows."
  for m in mods do
    unless env.header.moduleNames.contains m do throw <| IO.userError s!"Missing import {m}"
  for (pin, count) in [("086d6bf5", 233), ("96c4f21a", 234)] do
    let rows ← IO.FS.lines (folder ++ "/../" ++ pin ++ ".tsv")
    unless rows.size == count+1 do throw <| IO.userError "Incomplete revision table"
    let publicEnv ← importModules #[{module := heading pin ++ `Thms}] {} (level := .exported)
    let mut seen : NameHashSet := {}
    for row in rows.toList.drop 1 do
      let [_, src, _, _, dst, header, impl] := row.splitOn "\t" | throw <| IO.userError row
      let n := dst.toName
      unless !seen.contains src.toName && (← owner env n) == header.toName &&
          publicEnv.contains n do throw <| IO.userError s!"Wrong revision owner {n}"
      seen := seen.insert src.toName
      if impl != "-" then
        let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
        unless (← owner env p) == impl.toName && !publicEnv.contains p do
          throw <| IO.userError s!"Wrong hidden owner {p}"
    IO.println s!"{order} {pin} verified {seen.size} revision names."
  let roots := records env topics
  IO.println s!"{order} {roots.size} input records"
  owners env (roots.map (·.name))
