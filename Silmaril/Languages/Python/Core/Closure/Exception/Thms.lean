module

public import Silmaril.Languages.Python.Core.Closure.Exception.Defs

public section
namespace Silmaril.Languages.Python.Core.Closure.Exception

theorem readContext_fresh (heap : Heap) :
    readContext (unchainedStopIteration heap).2 (.exceptionInstance (.unchainedStopIteration ⟨heap.next⟩)) =
      .ok .none := by
  simp [unchainedStopIteration, readContext, Heap.allocate, Heap.reserve, Heap.lookup]

theorem readContext_untracked (heap : Heap) (kind : ExceptionClass) :
    readContext heap (.exceptionInstance (.empty kind)) = .error .unsupportedExceptionContext := rfl

end Silmaril.Languages.Python.Core.Closure.Exception
