module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Thms

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Examples

example : (created 5).heap.lookup ⟨0⟩ =
    some (some (.liveIteratorData (.functionGenerator (initial 5)))) := rfl

example : yielded.residual.lookupGlobal "x" = some (.int 0) := rfl
example : exhausted.residual.lookupGlobal "x" = none := rfl
example : yielded.heap.next = 3 ∧ exhausted.heap.next = 3 := ⟨rfl, rfl⟩
example : Core.Closure.Iterator.rangeCursor? yielded.heap .iterator ⟨2⟩ = some ⟨1, 1, 1⟩ := rfl
example : exhausted.heap.lookup ⟨0⟩ = some (some (.liveIteratorData .closedGenerator)) := rfl

#print axioms Source.analyze_rangeYieldDriver
#print axioms Compile.ModuleEntry.Functions.ModuleClass.use_assignTargets_callWith
#print axioms compiled_exists
#print axioms source_prefix_creates
#print axioms reached_initialization
#print axioms source_yields
#print axioms source_exhausts
#print axioms observe_one
#print axioms observe_empty
-- The installed #9860 controls remain separate and unchanged.
#print axioms CheckedRange.first_yield
#print axioms CheckedRange.second_exhaustion
#print axioms CheckedRange.empty_exhaustion

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Examples
