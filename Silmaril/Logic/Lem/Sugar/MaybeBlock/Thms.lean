module

public import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A reached pattern and an intentionally unmatched case -/

public section
namespace Silmaril.Logic.Lem.Sugar.MaybeBlock
open scoped Silmaril.Logic.Lem.Shallow
open Elaboration

variable (choose : (A : HOL.Pointed) → A.carrier)

private def group := (Shape.readNode (w choose) ns [] [] Fin.elim0 (.empty _) 40 expr.val resultTy).get
  (by lem_rfl)

/-- The original ascribed block has a flat triple payload. The typed
rule requires the same key for the annotation and the block. -/
theorem grouped : Shape.Grouping (w choose) ns [] [] Fin.elim0 (.empty _) expr.val
    (Source.applyT t (TupleShape.tuple [.nat,.nat,.nat])) := by
  have eq : (group choose).val.val = Source.applyT t (TupleShape.tuple [.nat,.nat,.nat]) :=
    of_decide_eq_true (by lem_rfl)
  exact eq ▸ (group choose).property

/-- The full ascribed source body checks under the declared option
operations and gives this value for every interpretation of the miss. -/
theorem verified : value choose = some (1, 1, 1) := by lem_rfl

/-- The refutable Boolean pattern in the second file cannot match.
The completion applies to the option, independently of its payload. -/
theorem onMismatch : missed choose = choose ⟨Option (Nat × Nat × Nat), none⟩ := by lem_rfl

/-- The first failure skips both remaining calls. On success the name
`x` used in both sums denotes the payload of the first action. -/
theorem Sixth.equation (f : Nat → Option Nat) (x : Nat) :
    Sixth.run choose f x =
      (f x).bind fun a => (f (a + 4)).bind fun b => f (a + b) := by lem_rfl

end Silmaril.Logic.Lem.Sugar.MaybeBlock
