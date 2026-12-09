module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionAttributes.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual

open Core.Closure (Failure Function Heap Value)

theorem prepare_missing (heap : Heap) (read : String → Except Failure Value) (site : Site)
    (template : Function) (fault : Failure) (missing : read site.inner = .error fault) :
    prepare heap read site template = .error fault := by
  simp [prepare, missing]

theorem prepare_saved (heap : Heap) (read : String → Except Failure Value) (site : Site)
    (template : Function) (callee : Value) (selected : read site.inner = .ok callee) :
    prepare heap read site template = .ok (callee, (Core.Closure.FunctionAttributes.create heap template).1,
      (Core.Closure.FunctionAttributes.create heap template).2) := by
  simp [prepare, selected]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual
