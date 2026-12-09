module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.CheckedRange

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange
open Core.Closure Core.Closure.Executor

theorem checked_exists (stop : Nat) :
    ∃ checked, Compile.ModuleEntry.Functions.check (source stop) = .ok checked ∧
      checked.tree = Source.rangeYieldScope ∧ checked.actions = [.defineGenerator "gen" (expected stop)] :=
  Proofs.checked_exists stop

theorem compiled_exists (stop : Nat) :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source stop) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected stop)] := Proofs.compiled_exists stop

theorem lowered_eq (stop : Nat) : lowered stop = some (expected stop) := Proofs.lowered_eq stop

theorem entry_publishes (stop : Nat) (session : Core.Module.Functions.Session) :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source stop) = .ok compiled ∧
      Compile.ModuleEntry.Functions.Run.advance compiled.table (.ready session compiled.instructions) =
        ([], .ready (session.bindGlobal "gen" (.generatorFunction (expected stop))) []) :=
  Proofs.entry_publishes stop session

theorem bound_eq (stop : Nat) : bound stop = .ok (initial stop) := Proofs.bound_eq stop

theorem create_entry (stop : Nat) :
    createFunctionGenerator Preparation.ordinary Heap.empty (expected stop) [] =
      .ok (.liveIterator ⟨0⟩) (entryHeap stop) := Proofs.create_entry stop

theorem invoke_entry (stop : Nat) (table : CodeTable) :
    invokeImmediate Preparation.ordinary Heap.empty [] (.generatorFunction (expected stop)) globals table =
      .ok (.liveIterator ⟨0⟩) (entryHeap stop) := Proofs.invoke_entry stop table

theorem initialization (stop : Nat) :
    Machine.RangeInit.Step globals ⟨entryHeap stop, initial stop⟩ (.cursor 2)
      ⟨rangeHeap stop, waiting stop⟩ := Proofs.initialization stop

theorem initialization_derives (stop : Nat) :
    Semantics.SOS.Derives (RangeInit.rules globals)
      (.step ⟨entryHeap stop, initial stop⟩ (.cursor 2) ⟨rangeHeap stop, waiting stop⟩) :=
  Proofs.initialization_derives stop

theorem first_pull : Machine.LivePull.Step ⟨rangeHeap 1, waiting 1⟩ (.value (.int 0))
    ⟨pulledHeap 1, ⟨[some (.int 0)], [], some ⟨0, 2, [.yieldValue (.local 0)],
      some [.yieldValue (.local 0)]⟩, none⟩⟩ := Proofs.first_pull

theorem first_exhaustion : Machine.Exhaustion.Step ⟨rangeHeap 0, waiting 0⟩ .exhausted
    ⟨rangeHeap 0, Machine.Exhaustion.resume (waiting 0)⟩ := Proofs.first_exhaustion

theorem first_yield (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (entryHeap 1) (.liveIterator ⟨0⟩) table =
      .ok (.int 0) (yieldedHeap 1) := Proofs.first_yield table

theorem second_exhaustion (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (yieldedHeap 1) (.liveIterator ⟨0⟩) table =
      .error stopGenerator (closedHeap (yieldedHeap 1)) := Proofs.second_exhaustion table

theorem empty_exhaustion (table : CodeTable) :
    advanceIteratorWith Preparation.ordinary globals (entryHeap 0) (.liveIterator ⟨0⟩) table =
      .error stopGenerator (closedHeap (rangeHeap 0)) := Proofs.empty_exhaustion table

end Silmaril.Languages.Python.Symbolic.CheckedRange
