module

public import Silmaril.Languages.Python.Core.Closure.FunctionAttributes.Defs
public import Silmaril.Languages.Python.Core.Closure.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.FunctionAttributes

theorem create_code (heap : Heap) (function : Function) :
    (create heap function).1.code = function.code := rfl

theorem create_distinct (heap : Heap) (function : Function) :
    (create (create heap function).2 function).1.attributeSlot ≠ (create heap function).1.attributeSlot := by
  simpa [create] using Heap.allocate_distinct heap (.dictionaryData []) (.dictionaryData [])

theorem create_empty (heap : Heap) (function : Function) :
    (create heap function).2.lookup ⟨heap.next⟩ = some (some (.dictionaryData [])) :=
  Heap.lookup_allocate_new heap (.dictionaryData [])

end Silmaril.Languages.Python.Core.Closure.FunctionAttributes
