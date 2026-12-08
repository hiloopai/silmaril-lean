module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.CheckedRange.Driver.Execution

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Proofs
open Compile.ModuleEntry.Functions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem compiled_exists (stop : Nat) :
    ∃ compiled, Run.compile (source stop) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected stop),
        .call (.bindGlobal "it") "gen" [], .call (.bindGlobal "x") "next" [.readGlobal "it"]] := by
  have analyzed : Source.analyze (source stop) = .ok Source.rangeYieldDriverScope :=
    Source.analyze_rangeYieldDriver _
  cases result : Run.compile (source stop) with
  | error failure =>
    unfold Run.compile Run.compileWithLocalModules check at result
    split at result
    · simp_all
    · rename_i tree same
      have equal := Except.ok.inj (analyzed.symm.trans same)
      subst tree
      conv_lhs at result => cbv
      simp only [ModuleClass.use_assignTargets_callWith _ _ _ "gen" _ (by decide)] at result
      conv_lhs at result => cbv
      simp only [ModuleClass.use_assignTargets_callWith _ _ _ "next" _ (by decide)] at result
      conv_lhs at result => cbv
      contradiction
  | ok compiled =>
    refine ⟨compiled, rfl, ?_⟩
    unfold Run.compile Run.compileWithLocalModules check at result
    split at result
    · simp_all
    · rename_i tree same
      have equal := Except.ok.inj (analyzed.symm.trans same)
      subst tree
      conv_lhs at result => cbv
      simp only [ModuleClass.use_assignTargets_callWith _ _ _ "gen" _ (by decide)] at result
      conv_lhs at result => cbv
      simp only [ModuleClass.use_assignTargets_callWith _ _ _ "next" _ (by decide)] at result
      conv_lhs at result => cbv
      cases result
      rfl

theorem source_prefix_creates (stop : Nat) :
    ∃ compiled, Run.compile (source stop) = .ok compiled ∧
      Run.Seeded.runInstructions stockSpace (compiled.instructions.take 2) compiled.table = created stop := by
  obtain ⟨compiled, accepted, instructions⟩ := compiled_exists stop
  refine ⟨compiled, accepted, ?_⟩
  rw [instructions]
  exact execute_prefix stop _ _

theorem source_yields :
    ∃ compiled, Run.compile (source 1) = .ok compiled ∧
      Run.Seeded.run stockSpace compiled = yielded := by
  obtain ⟨compiled, accepted, instructions⟩ := compiled_exists 1
  refine ⟨compiled, accepted, ?_⟩
  unfold Run.Seeded.run
  rw [instructions]
  exact execute_one _ _

theorem source_exhausts :
    ∃ compiled, Run.compile (source 0) = .ok compiled ∧
      Run.Seeded.run stockSpace compiled = exhausted := by
  obtain ⟨compiled, accepted, instructions⟩ := compiled_exists 0
  refine ⟨compiled, accepted, ?_⟩
  unfold Run.Seeded.run
  rw [instructions]
  exact execute_empty _ _

theorem observe_one : observe 1 = some yielded := by
  obtain ⟨compiled, accepted, execution⟩ := source_yields
  simp only [observe, accepted, execution]

theorem observe_empty : observe 0 = some exhausted := by
  obtain ⟨compiled, accepted, execution⟩ := source_exhausts
  simp only [observe, accepted, execution]

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Proofs
