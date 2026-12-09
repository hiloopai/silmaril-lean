module

public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.FrozenListIndex

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions

theorem ready (state : State) (address : Address) (rows : List Lists.Value)
    (index value : Lists.Value) (offset : Fin rows.length)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length index = .ok offset) :
    writeIndex (.list address) index value state = .error
      (indexedListWriteError state.frozenListIndexDiagnostic (.frozen address)) state := by
  simp [writeIndex, writeListIndex, updateCell, listElements, projectCell, getCell,
    editCell, indexedListWriteResult, found, normalized, bind, EStateM.bind, Except.bind,
    Except.pure, fromExcept, pure, EStateM.pure]

theorem invalid (state : State) (address : Address) (rows : List Lists.Value)
    (index value : Lists.Value) (fault : Lists.Error)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length index = .error fault) :
    writeIndex (.list address) index value state = .error
      (indexedListWriteError state.frozenListIndexDiagnostic fault) state := by
  simp [writeIndex, writeListIndex, updateCell, listElements, projectCell, getCell,
    indexedListWriteResult, found, normalized, bind, EStateM.bind, Except.bind,
    fromExcept, pure, EStateM.pure] <;> rfl

theorem plain_exec {program : Program} {available : List DeclarationId} {before rhsState receiverState state : State}
    {rhs receiver index : Lowering.Expr} {value key : Lists.Value} {address : Address} {rows : List Lists.Value}
    {offset : Fin rows.length}
    (rhsRan : ExecExpr program available before rhs (.ok value rhsState))
    (receiverRan : ExecExpr program available rhsState receiver (.ok (.list address) receiverState))
    (indexRan : ExecExpr program available receiverState index (.ok key state))
    (enabled : state.frozenListIndexDiagnostic = true)
    (found : state.heap[address]? = some ⟨.list rows, true⟩)
    (normalized : normalizeIndex rows.length key = .ok offset) :
    Exec program available before (.setIndexExpr receiver index rhs) (.error (.frozenListIndex address) state) := by
  have write : writePlainIndex (.list address) key value state = .error (.frozenListIndex address) state := by
    simpa [writePlainIndex, indexedListWriteError, enabled] using ready state address rows key value offset found normalized
  simpa only [write, Outcome.resume] using
    (Exec.setIndexExpr rhsRan receiverRan (out := .ok key state) indexRan)

end Silmaril.Proofs.Languages.Starlark.Functions.FrozenListIndex
