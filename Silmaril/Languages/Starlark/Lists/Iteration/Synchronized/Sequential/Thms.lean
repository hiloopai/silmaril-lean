module

public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Sequential.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized.Sequential

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

open Proofs.Languages.Starlark.Lists.Iteration.SequentialRows

theorem sequentialRowSteps_iff (columns : List SequentialCursor) (row : SequentialRow) :
    SequentialRowSteps columns row ↔ stepSequentialRow columns = row := row_iff columns row

/-- The non-advancing end test distinguishes an extra complete row from a
final partial row; the latter retains its original left-to-right steps. -/
theorem sequentialRowSteps_end {columns : List SequentialCursor} {row : SequentialRow} (ran : SequentialRowSteps columns row) :
    rowHasEnd columns = (match row with | .full _ => false | .short .. => true) := row_end ran

theorem scansSequentialRows_iff (fuel : Nat) (columns : List SequentialCursor) (rows) (stop) :
    ScansSequentialRows fuel columns rows stop ↔ scanSequentialRows fuel columns = (rows, stop) :=
  scan_iff fuel columns rows stop

theorem scansSequentialRows_count {fuel columns rows stop} (ran : ScansSequentialRows fuel columns rows stop) :
    rows.length ≤ fuel ∧ (match stop with | .limit _ => rows.length = fuel | _ => True) := scan_count ran

end Silmaril.Languages.Starlark.Lists.Iteration
