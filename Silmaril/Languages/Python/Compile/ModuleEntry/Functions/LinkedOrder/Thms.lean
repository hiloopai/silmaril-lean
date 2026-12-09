module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder

open Core.Closure (Function LinkedInstance)

theorem select_direct (op : Direction) (left right : LinkedInstance) (fn : Function) :
    select op left right (some (op.direct, fn)) = .ok ⟨op.direct, fn, left, right⟩ := by
  cases op <;> rfl

theorem select_reflected (op : Direction) (left right : LinkedInstance) (fn : Function) :
    select op left right (some (op.reflected, fn)) = .ok ⟨op.reflected, fn, right, left⟩ := by
  cases op <;> rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder
