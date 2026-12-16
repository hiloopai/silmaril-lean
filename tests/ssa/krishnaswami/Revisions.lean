module

import Silmaril.SSA.KrishnaswamiRevised.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Checks for the two revisions of Neel Krishnaswami's SSA calculus

From the project root, build `+Silmaril.SSA.KrishnaswamiRevised.Thms` and
run `lake env lean -DwarningAsError=true tests/ssa/krishnaswami/Revisions.lean`.
-/

namespace SSA

open Ref Nom

-- Distinguish the two restrictions even where a legacy theorem name mentions
-- only effect transfer. Intersection and existential equations remain enabled.
example : CRuleRev.NoEqEffect .fixUnif ∧ CRuleRev.NoEqEffect .det := by decide
example : ¬ CRuleRev.NoDet .fixUnif ∧ ¬ CRuleRev.NoDet .det := by decide
example : CRuleRev.NoDet .eqMeet ∧ CRuleRev.NoDet .eqExLab := by decide

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The new rules have semantic proofs for the standard typed interpretation.
example : (Std.teqEqRev 𝔸).Unif := Std.unif_teqEq
example : (Std.teqEqRev 𝔸).DetSound (Std.effSem 𝔸) := Std.detSound_teqEq

-- The generic revised release law applies to the original heap model.
example {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : (Std.thr 𝔸).Tr X) :
    PoolEqT (Std.thr 𝔸)
      (detachT (Std.thr 𝔸) a (releaseT (Std.thr 𝔸) ℓ r))
      (releaseT (Std.thr 𝔸) ℓ (detachT (Std.thr 𝔸) a r)) :=
  Std.poolEqTRev_iff_pinned.mp (poolLaw_detachReleaseRev a ℓ r)

-- A proof using the revised derivation also has the original conclusion.
example : TEqAt Std.lty7 (Std.prog3 (𝔸 := 𝔸)) Std.exit7 (Ref.obsA (Std.thr 𝔸) [] ⊤ ∅) :=
  Std.prog3_teqRev.toPinned

end SSA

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
  let versions := [`Krishnaswami, `KrishnaswamiExtensions, `KrishnaswamiRevised]
  let env ← importModules #[{module := `Silmaril.SSA.KrishnaswamiRevised.Thms}] {}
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
          -- Count an area/topic once, even when both revisions implement it.
          if let .str (.str (.str prefixName area) topic) "Thms" := m.module then
            if prefixName == pre && area != "Compatibility" then
              topics := topics.insert (.str (.str .anonymous area) topic)
        modules := modules + 1
        roots := roots ++ data.constants
  unless topics.size == 507 do throwError "Expected 507 topics, found {topics.size}"
  checkAxioms env roots
  logInfo m!"Audited {roots.size} constants ({(roots.filter (·.isTheorem)).size} theorems) \
    in {modules} modules covering {topics.size} source topics."
