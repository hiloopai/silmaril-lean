module
public import Silmaril.Languages.Python.Core.Closure.Defs

/-! Definition-time module values for linked functions. -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.FunctionModule

/-- Capture a value from the module's actual globals, not a combined name
resolver. The caller must distinguish an absent key from an unrepresented
value before calling. A live value is retained, not copied or coerced. -/
def capture (heap : Heap) (function : Function) (moduleName : Option Value) : Function × Heap :=
  let (slot, reached) := heap.allocate (moduleName.getD .none)
  ({ function with moduleSlot := some slot }, reached)

/-- Read the private slot of this exact function. No name or code-table
lookup takes part in readback. Untracked or dangling functions refuse. -/
def read (heap : Heap) : Value → Option Value
  | .function function => function.moduleSlot.bind fun slot => (heap.lookup slot).join
  | _ => none

end Silmaril.Languages.Python.Core.Closure.FunctionModule
