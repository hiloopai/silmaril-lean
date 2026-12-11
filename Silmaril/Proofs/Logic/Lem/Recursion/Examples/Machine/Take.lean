module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Equality
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Numbers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value
variable {α : Type}

private def rev (xs : List α) : List α × (List α → List α → List α) :=
  xs.foldr (fun x p => (x :: p.1, fun _ z => p.2 p.1 (x :: z))) ([], fun _ z => z)

private theorem rev_eq (xs ys z : List α) : (rev xs).2 ys z = xs.reverse ++ z := by
  induction xs generalizing ys z with
  | nil => rfl
  | cons x xs ih =>
    change (rev xs).2 (rev xs).1 (x :: z) = _
    simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev F (α : Type) := Nat → List α → List α → List α × List α

private def tabulate (zeroValue : Nat) (pred : Nat → Nat) (xs : List α) : List α × F α :=
  let cut : F α := fun _ l acc => ((rev acc).2 acc [], l)
  xs.foldr (fun x p => (x :: p.1, fun n l acc =>
    if equal n zeroValue then cut n l acc else p.2 (pred n) p.1 (x :: acc)))
    ([], fun n l acc => if equal n zeroValue then cut n l acc else cut n l acc)

private abbrev table := @tabulate α 0 (· - 1)

private theorem table_eq (xs acc : List α) (n : Nat) :
    (table xs).1 = xs ∧ (table xs).2 n xs acc = (acc.reverse ++ xs.take n, xs.drop n) := by
  induction xs generalizing n acc with
  | nil => simp [table, tabulate, rev_eq]
  | cons x xs ih =>
    refine ⟨congrArg (List.cons x) (ih acc n).1, ?_⟩
    change (if equal n 0 then ((rev acc).2 acc [], x :: xs) else (table xs).2 (n-1) (table xs).1 (x :: acc)) = _
    rw [(ih acc n).1]
    cases n with
    | zero => simp [equal_iff, rev_eq]
    | succ k => simp [equal_iff, (ih (x :: acc) k).2, List.append_assoc]

variable (isa : Bool) (δ : TyEnv 1)

private theorem code (n : Nat) (xs acc : List (δ 0).carrier) :
    (value isa .take).apply δ n xs acc =
      (tabulate (number isa δ true 0) (fun i => arith isa δ true i (number isa δ true 1)) xs).2 n xs acc := by
  cases isa <;> lem_rfl

theorem take_eq : (value isa .take).apply δ = expected isa .take δ := by
  funext n xs acc
  erw [code, number_eq, arith_eq, number_eq]
  exact (table_eq xs acc n).2

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
