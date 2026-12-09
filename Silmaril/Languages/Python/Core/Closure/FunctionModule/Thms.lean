module

public import Silmaril.Languages.Python.Core.Closure.FunctionModule.Defs
import Silmaril.Languages.Python.Core.Closure.Thms

public section
namespace Silmaril.Languages.Python.Core.Closure.FunctionModule

/-- Readback returns the exact saved value, including a reference rather
than the contents of a mutable object. -/
theorem read_capture (heap : Heap) (function : Function) (name : Option Value) :
    read (capture heap function name).2 (.function (capture heap function name).1) =
      some (name.getD .none) := by
  simp [capture, read, Heap.lookup_allocate_new]

theorem read_withoutSlot (heap : Heap) (function : Function) (absent : function.moduleSlot = none) :
    read heap (.function function) = none := by simp [read, absent]

end Silmaril.Languages.Python.Core.Closure.FunctionModule
