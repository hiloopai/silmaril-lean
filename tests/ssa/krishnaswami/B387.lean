module

import Silmaril.SSA.KrishnaswamiB387.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Neel Krishnaswami's SSA calculus at b387723

Run from the project root after building `+Silmaril.SSA.KrishnaswamiB387.Thms`.
The examples use ordinary imports. The transitive axiom check uses private
data so it can follow proofs through non-public imports.
-/

open SSA

example : Ref.PoolThreadLawsD16 (Std.thrD16 ℤ) (Std.effSemD16 ℤ) (Std.effD16 ℤ) :=
  Std.poolThreadLaws_std

noncomputable example : (RAV.over ℤ).MsgOrder := RAV.msgOrder ℤ

example {m n : RAV.Mem ℤ} (h : RAV.MLe m n) (h' : RAV.MLe n m) : m = n :=
  h.antisymm h'

example {V : RA.View ℤ} {m m' : RAV.Mem ℤ} {B : Finset ℤ} {x : Val ℤ}
    (h : RAV.RPoolExits (RAV.overT ℤ).MR (RAV.lockPool ℤ, RAV.Views.init V) m B x m') :
    ∃ p, SepAlg.Join p m m' :=
  RAV.lockPool_exits_frame h

-- Both signatures remain public.
#check RAV.run_tripleTotal_std
#check RAV.run_tripleTotal_stdB387
#check Pool.ShLeB387.iff_shLe
#check RAV.ctxEq_std_of_noDet_noFixUnif

open Lean

/-- Start with all constants of the local modules. Use private data to
check bodies, including the proofs hidden by ordinary imports. -/
private meta def checkAxioms (env : Environment) (roots : Array ConstantInfo) : IO Unit := do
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

run_cmd do
  let versions := [`Krishnaswami, `KrishnaswamiExtensions, `KrishnaswamiRevised,
    `KrishnaswamiDec16, `KrishnaswamiB387]
  let env ← importModules #[{module := `Silmaril.SSA.KrishnaswamiB387.Thms}] {}
    (level := .private)
  let mut roots : Array ConstantInfo := #[]
  let mut topics : NameHashSet := {}
  let mut modules : Nat := 0
  for v in versions do
    for tree in [`Silmaril.SSA, `Silmaril.Proofs.SSA] do
      let pre := tree ++ v
      let dir := pre.toString.replace "." "/"
      forEachModuleInDir dir fun suffix => do
        unless (env.getModuleIdx? (pre ++ suffix)).isSome do
          throwError "Missing import for {pre ++ suffix}"
      for m in env.header.modules, data in env.header.moduleData do
        unless pre.isPrefixOf m.module do continue
        unless m.importAll && m.hasData && data.isModule do
          throwError "Incomplete data for {m.module}"
        unless ← (modToFilePath "." m.module "lean").pathExists do
          throwError "Missing source for {m.module}"
        if tree == `Silmaril.SSA then
          for dep in data.imports do
            if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
              throwError "{m.module} exposes {dep.module}"
          -- Count an area/topic once, even when several revisions implement it.
          if let .str (.str (.str prefixName area) topic) "Thms" := m.module then
            if prefixName == pre && area != "Compatibility" then
              topics := topics.insert (.str (.str .anonymous area) topic)
        modules := modules + 1
        roots := roots ++ data.constants
  -- 583 at this revision plus eight earlier topics retained for compatibility.
  unless topics.size == 591 do throwError "Expected 591 topics, found {topics.size}"
  checkAxioms env roots
  logInfo m!"Audited {roots.size} constants ({(roots.filter (·.isTheorem)).size} theorems) \
    in {modules} modules covering {topics.size} source topics."
