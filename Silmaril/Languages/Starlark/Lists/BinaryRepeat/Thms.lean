module

public import Silmaril.Languages.Starlark.Lists.BinaryRepeat.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.BinaryRepeat

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryRepeat

theorem copies_iff (state : State) (payload : Array UInt8) (count : Int) (out : Outcome Value) :
    Copies state payload count out ↔ copy payload count state = out :=
  Proofs.Languages.Starlark.Lists.BinaryRepeat.copies_iff state payload count out

theorem size_of_copy {state : State} {payload result : Array UInt8} {count : Int} {final : State}
    (h : Copies state payload count (.ok (.bytes result) final)) :
    result.size = payload.size * count.toNat ∧ result.size ≤ sequenceSizeLimit :=
  Proofs.Languages.Starlark.Lists.BinaryRepeat.size_of_copy h

theorem apply_iff {payload : Array UInt8} {count : Int} {args : List Value}
    (operands : Operands payload count args) (state : State) (out : Outcome Value) :
    Copies state payload count out ↔ ScalarOp.apply (.binary .mul) args state = out := by
  cases operands <;> exact copies_iff state payload count out

theorem runs_iff {payload : Array UInt8} {count : Int} {args : List Value}
    (operands : Operands payload count args) (state : State) (out : Outcome Value) :
    (ScalarOp.binary .mul).Runs (.ok args state) out ↔ Copies state payload count out :=
  (ScalarOp.runs_iff_apply _ _ _).trans (apply_iff operands state out).symm

end Silmaril.Languages.Starlark.Lists.BinaryRepeat
