module

public import Silmaril.Languages.Starlark.Lists.BytesTextAdd.Defs
public import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Languages.Starlark.Lists.BytesTextAdd

/-- Reject the evaluated pair without reading its payloads or modifying any state. -/
theorem apply_error {args : List Value} {order : BytesTextOrder}
    (mixed : Operands args order) (reached : State) :
    (ScalarOp.binary .add).apply args reached = .error (.bytesTextAdd order) reached := by
  cases mixed <;> rfl

theorem runs_error {args : List Value} {order : BytesTextOrder}
    (mixed : Operands args order) (reached : State) :
    (ScalarOp.binary .add).Runs (.ok args reached) (.error (.bytesTextAdd order) reached) :=
  (ScalarOp.runs_iff_apply _ _ _).mpr (apply_error mixed reached)

end Silmaril.Languages.Starlark.Lists.BytesTextAdd
