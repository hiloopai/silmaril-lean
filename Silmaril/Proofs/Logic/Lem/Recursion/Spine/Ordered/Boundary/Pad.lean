module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000

variable {α : Type}
private abbrev Pad (α : Type) := Nat → α → List α → List α
private def test (n : Nat) := if decide (n < 0) then false else decide (n ≤ 0)
private def seed : List α × Pad α := ([], fun n s _ => if test n then [] else List.replicate n s)
private def step (x : α) (p : List α × Pad α) : List α × Pad α :=
  (x :: p.1, fun n s _ => if test n then [] else x :: p.2 (n-1) s p.1)

private theorem code (isa : Bool) (δ : TyEnv 1) : pad isa δ =
    fun n s xs => (xs.foldr step seed).2 n s xs := by cases isa <;> lem_rfl

private theorem fold (xs : List α) (n : Nat) (s : α) (ys : List α) :
    (xs.foldr step seed).2 n s ys = xs.take n ++ List.replicate (n - xs.length) s := by
  induction xs generalizing n ys with
  | nil => cases n <;> simp [seed, test]
  | cons x xs ih => cases n <;> simp [step, test, ih]

theorem padded (isa : Bool) (δ : TyEnv 1) (n : Nat) (s : (δ 0).carrier) (xs : List (δ 0).carrier) :
    pad isa δ n s xs = xs.take n ++ List.replicate (n - xs.length) s := by rw [code]; exact fold ..

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples.Proofs
