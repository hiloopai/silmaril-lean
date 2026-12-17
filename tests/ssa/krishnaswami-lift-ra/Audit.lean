module

import Lean
import Lean.Util.FoldConsts

/-!
# Check the 44 versioned RA signatures from Neel Krishnaswami's ssa-v2

The older public kernel declarations are the references. Compare types
structurally after the substitutions below, including binder annotations.
Also check unique ownership, coverage and transitive axioms.
-/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiLift.RA
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiLift.RA
private def target := `SSA.V2cf150ea

private def previous (n : Name) : Name :=
  if n == `SSA.RAV.rSafe_overT then `SSA.Designated.RAV.rSafe_overT
  else if (`SSA.RAV.Atomic).isPrefixOf n then n.replacePrefix `SSA `SSA.RunOrder
  else n.replacePrefix `SSA `SSA.Vff77e904

-- No substitution under an arbitrary SSA namespace. Only the rule system,
-- its judgement and effect types, and the stage algebra have changed.
private def liftName (n : Name) : Name := Id.run do
  if n == `SSA.Vff77e904.Ref.CDerOn || n == `SSA.RunOrder.Ref.CDerOn then
    return `SSA.V60339516.Ref.CDerOn
  if n == `SSA.Designated.Ref.CJudg.Sem then return `SSA.Vff77e904.Ref.CJudg.SemSeg
  for stem in [`Ref.CJudg, `Ref.CEffAlg, `RAV.Atomic.aEff] do
    let p := `SSA.Designated ++ stem
    if p.isPrefixOf n then return n.replacePrefix p (`SSA.Vff77e904 ++ stem)
  return n

private def signature (f : Name → Name) : Expr → Expr
  | .const n us => .const (f n) us
  | .proj n i e => .proj (f n) i (signature f e)
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature f t) (signature f b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature f t) (signature f b) i
  | .letE n t v b d => .letE n.eraseMacroScopes (signature f t) (signature f v) (signature f b) d
  | .app g a => .app (signature f g) (signature f a)
  | .mdata _ b => signature f b
  | e => e

private def declarations (env : Environment) : IO NameHashSet := do
  let rows ← IO.FS.lines "tests/ssa/krishnaswami-lift-ra/names.tsv"
  let mut names : NameHashSet := {}
  let mut oldNames : NameHashSet := {}
  for row in rows do
    let [a, b] := row.splitOn "\t" | throw <| IO.userError "Expected two name columns"
    let src := a.toName
    let dest := b.toName
    unless (`SSA.RAV).isPrefixOf src || (`SSA.Ref.CDerOn).isPrefixOf src do
      throw <| IO.userError s!"Unexpected name {src}"
    unless dest == src.replacePrefix `SSA target && !names.contains dest do
      throw <| IO.userError s!"Wrong or duplicate mapping at {src}"
    names := names.insert dest
    let old := previous src
    oldNames := oldNames.insert old
    let some x := env.find? old | throw <| IO.userError s!"Missing old declaration {old}"
    let some y := env.find? dest | throw <| IO.userError s!"Missing new declaration {dest}"
    unless x.levelParams == y.levelParams &&
        (signature liftName x.type).equal (signature id y.type) do
      throw <| IO.userError s!"Signature mismatch at {dest}"
  unless names.size == 44 && oldNames.size == 44 do throw <| IO.userError "Expected 44 pairs"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, d in env.header.moduleData do
    let owns := root.isPrefixOf m.module
    if owns then
      for i in d.imports do
        if i.isExported && (`Silmaril.Proofs).isPrefixOf i.module then
          throw <| IO.userError s!"{m.module} re-exports {i.module}"
    for c in d.constants do
      unless owns || names.contains c.name || oldNames.contains c.name do continue
      unless owns == names.contains c.name && !seen.contains c.name do
        throw <| IO.userError s!"Duplicate or unexpected owner of {c.name}"
      seen := seen.insert c.name
  unless seen.size == 88 do throw <| IO.userError "Incomplete public inventory"
  IO.println "Checked 44 signatures and 88 unique public owners."
  return seen

private def axioms (env : Environment) (theorems : NameHashSet) : IO Unit := do
  -- Exported module data hides theorem bodies. Verify both versions in the full environment.
  for n in theorems.toList do
    let some c := env.find? n | throw <| IO.userError s!"Missing body for {n}"
    unless c.isTheorem do throw <| IO.userError s!"Expected a theorem for {n}"
  let mut todo := #[]
  let mut seen : NameHashSet := {}
  for m in [root, proofs] do
    forEachModuleInDir (m.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (m ++ suffix)).isSome do
        throw <| IO.userError s!"Missing module {m ++ suffix}"
  for m in env.header.modules, d in env.header.moduleData do
    if root.isPrefixOf m.module || proofs.isPrefixOf m.module then
      unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
      for c in d.constants do
        if seen.contains c.name then throw <| IO.userError s!"Duplicate {c.name}"
        todo := todo.push c
        seen := seen.insert c.name
  let count := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some c := todo.back? do
    todo := todo.pop
    if c.isAxiom && !allowed.contains c.name then throw <| IO.userError s!"Unexpected axiom {c.name}"
    for n in c.getUsedConstantsAsSet do
      if !seen.contains n then
        let some x := env.find? n | throw <| IO.userError s!"Missing {n}"
        seen := seen.insert n
        todo := todo.push x
  IO.println s!"Checked {count} constants including implementations. Axioms {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := root ++ `Thms}]
  let theorems ← declarations (← importModules imports {} (level := .exported))
  axioms (← importModules imports {} (level := .private)) theorems
