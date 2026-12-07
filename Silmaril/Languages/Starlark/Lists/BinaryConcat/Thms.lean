module

public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.BinaryConcat

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryConcat

/-- The exact octet result, or total-size error, with the entire reached state. -/
theorem joins_iff (state : State) (left right : Array UInt8) (out : Outcome Value) :
    Joins state left right out ↔ join left right state = out :=
  Proofs.Languages.Starlark.Lists.BinaryConcat.joins_iff state left right out

/-- The independent octet judgment is the ordinary `+` rule on two bytes values. -/
theorem runs_iff (state : State) (left right : Array UInt8) (out : Outcome Value) :
    (ScalarOp.binary .add).Runs (.ok [.bytes left, .bytes right] state) out ↔ Joins state left right out :=
  (ScalarOp.runs_iff_apply _ _ _).trans (joins_iff state left right out).symm

end Silmaril.Languages.Starlark.Lists.BinaryConcat
