module

import Lean
import Lean.Util.FoldConsts

/-!
Silmaril checks for [Neel Krishnaswami's guarded SC soundness](../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).
Compare historical declarations after changing only the total interpretation.
Use the full environment for proof dependencies and the exported one for visibility.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiStartedSC
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiStartedSC
private def ver := `SSA.V933cfb5a
private def client := `tests.ssa.«krishnaswami-started-sc».Client
private def lower := [`SSA.Ref.scTotCl, `SSA.Ref.scRunsTotClSafety, `SSA.SC.Pool.TotCl]

private def get (e : Environment) (n : Name) : IO ConstantInfo := do
  let some c := e.find? n | throw <| IO.userError s!"Missing {n}"
  return c

-- Matchers for the two by-cases definitions are compared by reduction.
-- The judgement, rule constructors, effects and level interpretation stay fixed.
private def guarded (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if lower.contains n then
        some (.const (n.replacePrefix `SSA `SSA.V5f8fd950) us)
      else if [`SSA.TotalMode.Ref.CJudg.Safe, `SSA.TotalMode.Ref.CJudg.Valid,
          `SSA.TotalMode.Ref.CJudg.Sem].contains n then
        some (.const (n.replacePrefix `SSA.TotalMode ver) us)
      else none
    | _ => none

-- Preserve binder annotations. Macro-generated local names differ by module.
private def signature : Expr → Expr
  | .forallE _ t b i => .forallE .anonymous (signature t) (signature b) i
  | .lam _ t b i => .lam .anonymous (signature t) (signature b) i
  | .letE _ t v b d => .letE .anonymous (signature t) (signature v) (signature b) d
  | .app f x => .app (signature f) (signature x)
  | .proj n i e => .proj n i (signature e)
  | .mdata _ e => signature e
  | e => e

private def inventory (pub e : Environment) : IO NameHashSet := do
  let mut names : NameHashSet := {}
  for row in ← IO.FS.lines "tests/ssa/krishnaswami-started-sc/names.tsv" do
    let [x, y] := row.splitOn "\t" | throw <| IO.userError "Invalid name pair"
    let n := x.toName.replacePrefix `SSA ver
    unless n == y.toName && !names.contains n do throw <| IO.userError s!"Invalid mapping {x}"
    names := names.insert n
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/started-sc-reached.tsv"
  let mut seen : NameHashSet := {}
  let mut kinds := #[]
  let mut direct := 0
  for row in rows.extract 1 rows.size do
    let [m, _, src, prev, kind, dep] := row.splitOn "\t" | throw <| IO.userError "Invalid source row"
    let n := src.toName.replacePrefix `SSA ver
    let old := prev.toName
    let owner := (m.toName.replacePrefix `SSA.SC api) ++ (if kind == "value" then `Defs else `Thms)
    unless names.contains n && !seen.contains n && !seen.contains old && pub.contains n &&
        pub.getModuleIdxFor? n == pub.getModuleIdx? owner do
      throw <| IO.userError s!"Wrong public owner or name mapping for {n}"
    seen := (seen.insert n).insert old
    kinds := kinds.push kind
    let x ← get e old
    let y ← get e n
    let refs := x.type.getUsedConstants ++ ((x.value?).map Expr.getUsedConstants).getD #[]
    let mode := if kind == "proof" then "-" else if refs.any lower.contains then "direct" else "indirect"
    unless dep == mode do throw <| IO.userError s!"Wrong dependency class at {n}"
    if mode == "direct" then direct := direct + 1
    unless x.levelParams == y.levelParams && (signature (guarded x.type)).equal (signature y.type) do
      throw <| IO.userError s!"Changed signature for {n}"
    if kind == "value" then
      let some a := x.value? | throw <| IO.userError s!"Missing value of {old}"
      let some b := y.value? | throw <| IO.userError s!"Missing value of {n}"
      unless x.isDefinition && y.isDefinition && Kernel.isDefEqGuarded e {} (guarded a) b do
        throw <| IO.userError s!"Changed definition at {n}"
    else
      unless x.isTheorem && y.isTheorem && (x.type == y.type) == (kind == "proof") do
        throw <| IO.userError s!"Wrong change class for {n}"
  unless names.size == 31 && seen.size == 62 && direct == 22 && kinds.count "type" == 25 &&
      kinds.count "value" == 4 && kinds.count "proof" == 2 do
    throw <| IO.userError "Incomplete SC mapping"
  IO.println "Checked 31 predecessor signatures and four definition values."
  return seen

private def owners (pub e : Environment) (pairs : NameHashSet) : IO (Array Name) := do
  let mut roots := #[]
  let mut watched := pairs
  for p in [api, impl] do
    forEachModuleInDir (p.toString.replace "." "/") fun suffix => do
      unless (e.getModuleIdx? (p ++ suffix)).isSome do throw <| IO.userError s!"Missing {p ++ suffix}"
  for m in e.header.modules, data in e.header.moduleData do
    unless api.isPrefixOf m.module || impl.isPrefixOf m.module || m.module == client do continue
    unless m.importAll && m.hasData && data.isModule do throw <| IO.userError s!"Missing {m.module} bodies"
    for i in data.imports do
      if (`Silmaril.Proofs).isPrefixOf i.module && (i.isExported || !impl.isPrefixOf i.module) then
        throw <| IO.userError s!"Unexpected proof import {i.module}"
    for c in data.constants do
      if c.isAxiom || (impl.isPrefixOf m.module && pub.contains c.name) then
        throw <| IO.userError s!"Unexpected declaration {c.name}"
      if api.isPrefixOf m.module && pub.contains c.name && !pairs.contains c.name &&
          !c.name.getString!.startsWith "match_" then
        throw <| IO.userError s!"Unmapped public name {c.name}"
      roots := roots.push c.name
      watched := watched.insert c.name
  let mut seen : NameHashSet := {}
  for m in e.header.modules, data in e.header.moduleData do
    for c in data.constants do
      unless watched.contains c.name do continue
      unless !seen.contains c.name && e.getModuleIdxFor? c.name == e.getModuleIdx? m.module do
        throw <| IO.userError s!"Duplicate or wrong owner of {c.name}"
      seen := seen.insert c.name
  unless seen.size == watched.size do throw <| IO.userError "Missing owners"
  IO.println s!"{seen.size} unique owners including predecessors and {roots.size} local constants."
  return roots

private def route (e : Environment) (src : Name) (deps : List Name) : IO Unit := do
  let some body := (← get e (ver ++ src)).value? true | throw <| IO.userError s!"Missing {src} proof"
  for n in deps do
    unless body.getUsedConstants.contains n do throw <| IO.userError s!"{src} must use {n}"

private def axioms (e : Environment) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : NameHashSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← get e n
    if c.isUnsafe || (c.isAxiom && !allowed.contains n) then
      throw <| IO.userError s!"Unapproved dependency {n}"
    for d in c.getUsedConstantsAsSet do pending := pending.push d
    if let .inductInfo i := c then pending := pending ++ i.ctors.toArray
    if let .recInfo r := c then
      for rule in r.rules do pending := pending ++ rule.rhs.getUsedConstants
  IO.println s!"{seen.size} transitive names. Axioms {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let inputs : Array Import := #[{module := api ++ `Thms}]
  let pub ← importModules inputs {} (level := .exported)
  let extra : Array Import := #[{module := client}, {module := `Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.TotCl.Thms}]
  let e ← importModules (inputs ++ extra) {} (level := .private)
  let roots ← owners pub e (← inventory pub e)
  route e `SC.Std.CDerOn.run_tripleTotal_below_std_noUnif [ver ++ `SC.Std.CDerOn.run_tripleTotal_below_std]
  route e `SC.Std.CDerOn.run_tripleTotal_below_std
    [ver ++ `SC.Std.scTotCl_run_tripleTotal_std, `SSA.V5f8fd950.SC.CEqRegRuns.totCl,
     ver ++ `SC.Std.CDerOn.sound_std]
  route e `SC.Std.scTotCl_run_tripleTotal_std [`SSA.V5f8fd950.Ref.scTotCl_run_tripleTotal]
  route e `SC.Std.CDerOn.sound_std [ver ++ `Ref.CDerOn.sem_pool, ver ++ `SC.Std.satOrderIn_totCl_std]
  route e `Ref.CDerOn.sem_pool [ver ++ `SC.EqSemRuns.pool_detSoundOrderIn_totCl, ver ++ `Ref.CDerOn.sound]
  route e `Ref.CDerOn.sound [ver ++ `Ref.CDerOn.soundIn_totCl]
  route e `Ref.CDerOn.soundIn_totCl [`SSA.V8360033b.Ref.CDerOn.soundIn, `SSA.V5f8fd950.Ref.scRunsTotClSafety]
  IO.println "Checked both scheduler proof routes through guarded SC soundness."
  axioms e roots
