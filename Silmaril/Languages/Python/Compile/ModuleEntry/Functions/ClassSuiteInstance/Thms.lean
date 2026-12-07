module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance

open Core.Closure

/-- A present local binding wins even if it cannot be projected. -/
theorem read_local (global : Heap → String → Except Failure Value) (heap : Heap)
    (fields : Fields) (key : String) (value : SuiteField) (found : fields.lookup key = some value) :
    read global heap fields key = project heap value := by simp [read, found]

/-- New keys follow all previously inserted fields. -/
theorem bind_new (fields : Fields) (key : String) (value : SuiteField) (fresh : fields.lookup key = none) :
    bind fields key value = fields ++ [(key, value)] := by simp [bind, fresh]

/-- Restoring an instance-valued local does not allocate or reconstruct it. -/
theorem project_instance (heap : Heap) (value : LinkedInstance) :
    project heap (.instanceRef value) = .ok (.linkedInstance value) := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance
