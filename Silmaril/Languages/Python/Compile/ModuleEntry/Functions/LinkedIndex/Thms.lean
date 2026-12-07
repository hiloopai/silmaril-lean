module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex

open Core.Closure
open Source (Scope Name)

theorem prepare_firstFault {scope : Scope} (read : Heap → Name → Except Failure Value)
    (plan : Plan scope) (heap reached : Heap) (sequence : Value) (failure : Failure)
    (display : plan.kind.save heap plan.items = .ok sequence reached)
    (missing : read reached plan.constructorName = .error failure) :
    prepare read plan heap = .error failure reached := by
  unfold prepare
  simp only [bind, EStateM.bind, display, Executor.withHeap, missing, Except.bind]

theorem settle_bool_refused (heap : Heap) (saved : Saved) (value : Bool) :
    settle heap saved (.bool value) = .error .unsupportedPreparedCall := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex
