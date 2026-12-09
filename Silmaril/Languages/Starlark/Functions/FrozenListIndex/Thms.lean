module

public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.FrozenListIndex

public section

namespace Silmaril.Languages.Starlark.Functions.FrozenListIndex

open Lists

/-- The default path has the exact original checked list-write outcome. -/
theorem write_default (state : State) (address : Address) (index value : Lists.Value)
    (disabled : state.frozenListIndexDiagnostic = false) :
    writeIndex (.list address) index value state = writeListIndex address index value state := by
  cases result : writeListIndex address index value state <;>
    simp [writeIndex, indexedListWriteResult, indexedListWriteError, disabled, result]

/-- Only a validated index reaches the frozen write guard. No field, frame,
iterator or reached trace changes, even if the address has an iterator guard. -/
theorem write_frozen (state : State) (address : Address) (rows : List Lists.Value)
    (index value : Lists.Value) (offset : Fin rows.length)
    (enabled : state.frozenListIndexDiagnostic = true)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length index = .ok offset) :
    writeIndex (.list address) index value state = .error (.frozenListIndex address) state := by
  simpa [enabled, indexedListWriteError] using
    Proofs.Languages.Starlark.Functions.FrozenListIndex.ready state address rows index value offset found normalized

/-- A range fault wins before the frozen guard, and remains unprojected. -/
theorem write_rangeFirst (state : State) (address : Address) (rows : List Lists.Value)
    (index value : Lists.Value) (raw : Int)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length index = .error (.indexRange raw rows.length)) :
    writeIndex (.list address) index value state = .error (.indexRange raw rows.length) state := by
  cases flag : state.frozenListIndexDiagnostic <;> simpa [flag, indexedListWriteError] using
    Proofs.Languages.Starlark.Functions.FrozenListIndex.invalid state address rows index value _ found normalized

/-- The operational statement and its denotation reach the same typed fault
on the state left by once-only RHS, receiver, and index evaluation. -/
theorem exec_plain_iff {program : Program} {available : List DeclarationId} {before rhsState receiverState state : State}
    {rhs receiver index : Lowering.Expr} {value key : Lists.Value} {address : Address} {rows : List Lists.Value}
    {offset : Fin rows.length} {out : Outcome Iteration.Flow}
    (rhsRan : ExecExpr program available before rhs (.ok value rhsState))
    (receiverRan : ExecExpr program available rhsState receiver (.ok (.list address) receiverState))
    (indexRan : ExecExpr program available receiverState index (.ok key state))
    (enabled : state.frozenListIndexDiagnostic = true)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length key = .ok offset) :
    Exec program available before (.setIndexExpr receiver index rhs) out ↔ .error (.frozenListIndex address) state = out := by
  rw [exec_iff_denoteBody,
    (exec_iff_denoteBody ..).mp (Proofs.Languages.Starlark.Functions.FrozenListIndex.plain_exec
      rhsRan receiverRan indexRan enabled found normalized)]

end Silmaril.Languages.Starlark.Functions.FrozenListIndex
