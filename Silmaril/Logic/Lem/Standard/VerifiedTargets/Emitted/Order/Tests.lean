module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # A nominal scrutinee inferred under a function binder -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
open scoped Shallow

private def files := lem_files% ["basic_classes.lem" => "type ordering = LT | EQ | GT
declare hol target_rep type ordering = `ordering`
declare hol target_rep function LT = `LESS`
declare hol target_rep function EQ = `EQUAL`
declare hol target_rep function GT = `GREATER`
assert branch : ((fun r -> (match r with GT -> false | _ -> true end)) EQ)"]

private def d := files.standard .hol (by lem_rfl)
private def fields (lt : String) :=
  ["hol", "claim", "basic_classesAuxiliary", "branch", "bool",
   "app", "abs", "ordering", "app", "app", "app", "app",
   "const", "ternaryComparisons", "ordering_CASE", "arr", "ordering", "arr", "bool", "arr", "bool", "arr", "bool", "bool",
   "bound", "0", lt, "true", "false", "const", "ternaryComparisons", "EQUAL", "ordering"]

private def test (lt : String) := (reader? d).any fun T => T.accepts (d := d) ["Basic_classes"] (fields lt)

-- Both expressions select EQ and evaluate to true. Only one reconstructs the wildcard.
example : test "true" = true := by lem_rfl
example : test "false" = false := by lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
