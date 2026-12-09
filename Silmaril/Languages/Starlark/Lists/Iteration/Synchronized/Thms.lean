module

public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

theorem stepsRow_iff (cursors : List Cursor) (out : Option (List Value × List Cursor)) :
    StepsRow cursors out ↔ advanceRow cursors = out :=
  Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized.row_iff cursors out

theorem collectsRows_iff (count : Nat) (cursors : List Cursor) (rows : List (List Value)) :
    CollectsRows count cursors rows ↔ synchronizedRows count cursors = rows :=
  Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized.rows_iff count cursors rows

/-- For nonempty inputs the requested count fits exactly when it fits every column. -/
theorem commonRemaining_shortest (count : Nat) (head : Cursor) (tail : List Cursor) :
    count ≤ commonRemaining (head :: tail) ↔ ∀ cursor ∈ head :: tail, count ≤ cursor.remaining :=
  Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized.shortest count head tail

/-- No row ends early when collecting exactly the shortest column's length. -/
theorem synchronizedRows_common_length (cursors : List Cursor) :
    (synchronizedRows (commonRemaining cursors) cursors).length = commonRemaining cursors :=
  Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized.common_length cursors

end Silmaril.Languages.Starlark.Lists.Iteration
