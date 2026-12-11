module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison
open Core
open scoped Shallow

variable (K : @Model (world true).types (world true).frag)

-- Both substitutions mention the same declaration.
theorem ordered :
    Equation.check (world true).symbolEq [] [andStep K, listStep .bool K] [listRef true .bool] ∧
    Equation.check (world true).symbolEq [] [listStep .bool K, andStep K] [listRef true .bool] = false ∧
    Equation.check (world true).symbolEq [] [andStep K, listStep .nat K] [listRef true .bool] = false :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

example (a : (andStep K).holds) (l : (listStep .bool K).holds) :
    slotAgrees (world true) K (listRef true .bool) :=
  Equation.discharge (ordered K).1 (by simp) (by simpa using And.intro a l) _ (by simp)

-- Keep the transitive dependency on conjunction but drop the unused
-- natural-number specialization of the same recursive declaration.
example : Equation.slice (world true).symbolEq
    [andStep K, listStep .bool K, listStep .nat K] [listRef true .bool] =
      ([], [andStep K, listStep .bool K]) := by lem_rfl

-- A later equation cannot discharge a dependency of an earlier one.
example : Equation.slice (world true).symbolEq
    [listStep .bool K, andStep K] [listRef true .bool] =
      ([andRef true], [listStep .bool K]) := by lem_rfl

-- The recursion equations hold even with a comparator that would
-- make the inline replacement by kernel equality unsound.
example (isa : Bool) :
    letI := (world isa).types
    ¬ Library.Lists.Equality.Structural ((listRef isa .bool).eval (world isa).runtime Fin.elim0 (fun _ _ => true)) :=
  fun h => Bool.false_ne_true (((selected_iff isa .bool _).mp h false true).mp rfl)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison
