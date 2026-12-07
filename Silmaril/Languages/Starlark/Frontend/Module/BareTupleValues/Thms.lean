module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import Silmaril.Proofs.Languages.Starlark.Frontend.BareTupleValues

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Functions Lowering Lists in
/-- Evaluate the items once, from left to right, then allocate the tuple.
A failed item skips allocation and preserves the exact state it reached. -/
theorem execExpr_bareTuple_iff (program : Program) (available : List DeclarationId) (items : List Lowering.Expr)
    (state : State) (out : Outcome Lists.Value) :
    ExecExpr program available state (.tuple items) out ↔
      Outcome.resume ((items.mapM (Lowering.denoteExpr program available)) state) allocateTuple = out :=
  Proofs.Languages.Starlark.Frontend.BareTupleValues.ordered program available items state out

open Functions Lowering Lists Iteration Comprehensions in
/-- When an item needs placement, the direct and scratch-lowered assignments
preserve the same complete state and first fault. -/
theorem exec_stagedBareTuple_assign_iff (program : Program) (available : List DeclarationId)
    (items : List Expression) (admitted : (Expression.tupleDisplay items).Admitted)
    (target : Binding) (state : State) (out : Outcome Flow) (free : ScratchFree state) (start : Nat := 0) :
    Exec program available state ((Expression.tupleDisplay items).body target) out ↔
      denoteBody program available ((Expression.tupleDisplay items).lower target start) state = out :=
  (Expression.tupleDisplay items).exec_iff_lowered program available admitted target state out free start

open Functions Lowering Lists Iteration Comprehensions in
/-- Both return routes evaluate the same tuple in order, and only return it if
all its elements finished. Staging keeps the reached frame on failure. -/
theorem exec_stagedBareTuple_return_iff (program : Program) (available : List DeclarationId)
    (items : List Expression) (admitted : (Expression.tupleDisplay items).Admitted)
    (state : State) (out : Outcome Flow) (free : ScratchFree state) (start : Nat := 0) :
    Exec program available state ((Expression.tupleDisplay items).returnCode directStages) out ↔
      denoteBody program available ((Expression.tupleDisplay items).returnCode (loweredStages start)) state = out :=
  (Expression.tupleDisplay items).exec_return_iff_lowered program available admitted state out free start

end Silmaril.Languages.Starlark.Frontend.Module
