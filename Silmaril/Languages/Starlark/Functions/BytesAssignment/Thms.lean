module

public import Silmaril.Languages.Starlark.Functions.BytesAssignment.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.BytesAssignment

public section

namespace Silmaril.Languages.Starlark.Functions.BytesAssignment

open Lists (State Outcome writeIndex writePlainIndex)
open Lists.Iteration (Flow)
open Comprehensions

/-- At the store, every subscript and RHS value gives the same refusal, with
exactly the state produced by the operands. -/
theorem write_exact (payload : Array UInt8) (index value : Lists.Value) (state : State) :
    writePlainIndex (.bytes payload) index value state = .error .bytesAssignmentTarget state := rfl

/-- Other receivers continue through the ordinary store. -/
theorem write_other (receiver index value : Lists.Value) (notBytes : ∀ b, receiver ≠ .bytes b) :
    writePlainIndex receiver index value = writeIndex receiver index value := by
  cases receiver <;> first | rfl | exact (notBytes _ rfl).elim

/-- The existing augmentation write-back is not reclassified. -/
theorem write_back_unprojected (payload : Array UInt8) (index value : Lists.Value) (state : State) :
    writeIndex (.bytes payload) index value state = .error .assignmentTarget state := rfl

theorem exec_of_stops {program : Program} {available : List DeclarationId} {initial : State}
    {receiver subscript rhs : Lowering.Expr} {out : Outcome Flow}
    (ran : Stops program available initial receiver subscript rhs out) :
    Exec program available initial (.setIndexExpr receiver subscript rhs) out :=
  Proofs.Languages.Starlark.Functions.BytesAssignment.exec_of_stops ran

/-- Scratch lowering preserves the precise fault and reached effects of the
staged store. The only frame changes discarded are the normal staging bindings. -/
theorem lower_reached (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (initial afterRhs afterReceiver reached : State)
    (value index : Lists.Value) (payload : Array UInt8)
    (right : denoteBody program available (rhs.compile directStages (argumentSlot 0)) initial = .ok .next afterRhs)
    (target : denoteBody program available (receiver.compile directStages (argumentSlot 1)) afterRhs = .ok .next afterReceiver)
    (key : denoteBody program available (subscript.compile directStages (argumentSlot 2)) afterReceiver = .ok .next reached)
    (savedRhs : reached.bindingValue (argumentSlot 0) = .ok value)
    (savedReceiver : reached.bindingValue (argumentSlot 1) = .ok (.bytes payload))
    (savedIndex : reached.bindingValue (argumentSlot 2) = .ok index)
    (receiverAdmitted : receiver.Admitted) (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (free : Lowering.ScratchFree initial) (start : Nat := 0) :
    denoteBody program available (setIndexCode receiver subscript rhs (loweredStages start)) initial =
      .error .bytesAssignmentTarget (restoreCaller initial reached) :=
  (exec_setIndex_iff_lowered program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted
    initial _ free start).mp (Proofs.Languages.Starlark.Functions.BytesAssignment.reached_exact
      program available receiver subscript rhs initial afterRhs afterReceiver reached value index payload
      right target key savedRhs savedReceiver savedIndex)

end Silmaril.Languages.Starlark.Functions.BytesAssignment
