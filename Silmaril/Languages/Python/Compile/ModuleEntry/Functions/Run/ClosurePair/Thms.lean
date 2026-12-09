module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair

/-- Admission certifies the straight-line stores and both local return reads. -/
theorem check_sound {layout : Core.Closure.Layout} {body : Core.Closure.Executor.Body layout}
    {known : Fin layout.locals → Bool} (checked : (check body known).isSome) : Returns body known :=
  ((check body known).get checked).down

theorem capturedBody_invoke {layout : Core.Closure.Layout}
    (callee : Core.Closure.Executor.Operand layout) (arguments : List (Core.Closure.Executor.Operand layout))
    (continuation : Core.Closure.Executor.Continuation layout) :
    capturedBody (.invoke callee arguments continuation) = false := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair
