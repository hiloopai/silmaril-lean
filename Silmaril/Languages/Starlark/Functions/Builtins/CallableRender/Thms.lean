module

public import Silmaril.Languages.Starlark.Functions.Builtins.CallableRender.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.CallableRender

open Lists

/-- With the runtime option off, argument preparation, result and reached
state are exactly those of the pre-existing primitive dispatch. -/
theorem invoke_default (program : Program) (state : State) (id : Builtin) (args : Actual)
    (disabled : state.callableRender = false) : invoke program id args state = Builtins.invoke id args state := by
  have noSelection : selected state id args = none := by
    unfold selected
    split
    · simp [disabled]
    · rfl
  simp only [invoke, noSelection]

/-- The conversion observes the exact reached heap and returns in that state
on either exit. It never enters, copies, or freezes the callable. -/
theorem invoke_enabled (program : Program) (state : State) (kind : StringRender) (value : Lists.Value)
    (enabled : state.callableRender = true) : invoke program (.stringRender kind) ⟨[value], []⟩ state =
      fromExcept (render program state.heap kind value) state := by
  simp [invoke, selected, enabled]

end Silmaril.Languages.Starlark.Functions.Builtins.CallableRender
