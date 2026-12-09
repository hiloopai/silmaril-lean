module

public import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Observation.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

open Lists

/-- The keyword failure wins over arity, and arity wins over either operand
check. Once reached, the operation neither reads nor changes the state. -/
theorem invoke_exact (actual : Actual) :
    invoke (.host .floatEq) actual = fromExcept (
      match actual.keywords with
      | (name, _) :: _ => .error (.builtinKeyword (.host .floatEq) name)
      | [] => match actual.positional with
        | [left, right] => pair left right
        | other => .error (.builtinArity (.host .floatEq) 2 2 other.length)) := by
  obtain ⟨positional, _ | ⟨⟨_, _⟩, _⟩⟩ := actual
  · rcases positional with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  · rfl

end Silmaril.Languages.Starlark.Functions.Builtins.FloatEq
