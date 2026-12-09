module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Defs

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Proofs
open Core.Closure Core.Closure.Executor

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked_exists (stop : Nat) :
    ∃ checked, Compile.ModuleEntry.Functions.check (source stop) = .ok checked ∧
      checked.tree = Source.rangeYieldScope ∧ checked.actions = [.defineGenerator "gen" (expected stop)] := by
  have analyzed : Source.analyze (source stop) = .ok Source.rangeYieldScope := Source.analyze_rangeYield _
  unfold Compile.ModuleEntry.Functions.check
  split
  · simp_all
  · rename_i tree same
    have equal := Except.ok.inj (analyzed.symm.trans same)
    subst tree
    exact ⟨_, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem lowered_eq (stop : Nat) : lowered stop = some (expected stop) := by
  obtain ⟨checked, accepted, tree, actions⟩ := checked_exists stop
  unfold lowered Compile.ModuleEntry.Functions.Run.compile Compile.ModuleEntry.Functions.Run.compileWithLocalModules
  rw [accepted]
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [actions]
  rfl

theorem bound_eq (stop : Nat) : bound stop = .ok (initial stop) := rfl

theorem compiled_exists (stop : Nat) :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source stop) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected stop)] := by
  have checked := lowered_eq stop
  unfold lowered at checked
  cases result : Compile.ModuleEntry.Functions.Run.compile (source stop) with
  | error error => simp [result] at checked
  | ok compiled =>
    refine ⟨compiled, rfl, ?_⟩
    simp only [result] at checked
    split at checked <;> simp_all

theorem entry_publishes (stop : Nat) (session : Core.Module.Functions.Session) :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source stop) = .ok compiled ∧
      Compile.ModuleEntry.Functions.Run.advance compiled.table (.ready session compiled.instructions) =
        ([], .ready (session.bindGlobal "gen" (.generatorFunction (expected stop))) []) := by
  obtain ⟨compiled, accepted, instructions⟩ := compiled_exists stop
  refine ⟨compiled, accepted, ?_⟩
  rw [instructions]
  rfl

theorem create_entry (stop : Nat) :
    createFunctionGenerator Preparation.ordinary Heap.empty (expected stop) [] =
      .ok (.liveIterator ⟨0⟩) (entryHeap stop) := rfl

theorem invoke_entry (stop : Nat) (table : CodeTable) :
    invokeImmediate Preparation.ordinary Heap.empty [] (.generatorFunction (expected stop)) globals table =
      .ok (.liveIterator ⟨0⟩) (entryHeap stop) := rfl

theorem initialization (stop : Nat) :
    Machine.RangeInit.Step globals ⟨entryHeap stop, initial stop⟩ (.cursor 2)
      ⟨rangeHeap stop, waiting stop⟩ := .acquire rfl rfl rfl rfl rfl

theorem initialization_derives (stop : Nat) :
    Semantics.SOS.Derives (RangeInit.rules globals)
      (.step ⟨entryHeap stop, initial stop⟩ (.cursor 2) ⟨rangeHeap stop, waiting stop⟩) :=
  (RangeInit.step_iff_derivation ..).mp (initialization stop)

theorem first_pull : Machine.LivePull.Step ⟨rangeHeap 1, waiting 1⟩ (.value (.int 0))
    ⟨pulledHeap 1, ⟨[some (.int 0)], [], some ⟨0, 2, [.yieldValue (.local 0)],
      some [.yieldValue (.local 0)]⟩, none⟩⟩ :=
  RangeInit.first_pull (entryHeap 1) (pulledHeap 1) (range 1) (initial 1) _
    0 [.yieldValue (.local 0)] [] 0 ⟨1, 1, 1⟩ rfl rfl rfl

theorem first_exhaustion : Machine.Exhaustion.Step ⟨rangeHeap 0, waiting 0⟩ .exhausted
    ⟨rangeHeap 0, Machine.Exhaustion.resume (waiting 0)⟩ :=
  RangeInit.first_exhaustion (entryHeap 0) (range 0) (initial 0) 0 [.yieldValue (.local 0)] [] rfl

theorem first_yield (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (entryHeap 1) (.liveIterator ⟨0⟩) table =
      .ok (.int 0) (yieldedHeap 1) := rfl

theorem second_exhaustion (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (yieldedHeap 1) (.liveIterator ⟨0⟩) table =
      .error stopGenerator (closedHeap (yieldedHeap 1)) := rfl

theorem empty_exhaustion (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (entryHeap 0) (.liveIterator ⟨0⟩) table =
      .error stopGenerator (closedHeap (rangeHeap 0)) := rfl

end Silmaril.Languages.Python.Symbolic.CheckedRange.Proofs
