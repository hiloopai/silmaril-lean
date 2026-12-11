module

public import Silmaril.Logic.Lem.Recursion.Spine.DestInit.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The two folds and the Maybe wrapper in List.dest_init -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.DestInit.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 40000

variable {α : Type}

private def rev (xs : List α) : List α × (List α → List α → List α) :=
  xs.foldr (fun x p => (x :: p.1, fun _ ys => p.2 p.1 (x :: ys))) ([], fun _ ys => ys)

private theorem rev_eq (xs : List α) : (rev xs).2 xs [] = xs.reverse := by
  apply Library.Lists.Equations.reverse_eq (fun l r => (rev l).2 l r) (fun _ => rfl)
  intro x l r
  cases l <;> rfl

private abbrev Fn (α : Type) := List α → α → List α → List α × α

private def table (xs : List α) : List α × Fn α :=
  xs.foldr (fun x p => (x :: p.1, fun acc y _ => p.2 (y :: acc) x p.1))
    ([], fun acc y _ => ((rev acc).2 acc [], y))

private theorem reconstruct (xs acc : List α) (y : α) (input : List α) :
    let p := (table xs).2 acc y input
    p.1 ++ [p.2] = acc.reverse ++ y :: xs := by
  induction xs generalizing acc y input with
  | nil => exact congrArg (· ++ [y]) (rev_eq acc)
  | cons x xs ih =>
    change let p := (table xs).2 (y :: acc) x (table xs).1; p.1 ++ [p.2] = _
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (y :: acc) x (table xs).1

private theorem table_eq (acc : List α) (y : α) (xs : List α) :
    (table xs).2 acc y xs = expected acc y xs := by
  have e := reconstruct xs acc y xs
  unfold expected
  rw [← e]
  simp

variable (isa : Bool) (δ : TyEnv 1) (acc : List (δ 0).carrier) (y : (δ 0).carrier) (xs : List (δ 0).carrier)

private theorem code : (value isa).apply δ acc y xs = (table xs).2 acc y xs := by cases isa <;> lem_rfl

theorem linked : (value isa).apply δ = @expected (δ 0).carrier :=
  funext fun a => funext fun x => funext fun l => (code isa δ a x l).trans (table_eq a x l)

theorem body_eq : @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = (value isa).apply δ :=
  by cases isa <;> lem_rfl

theorem no_self : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨1, ty⟩ := by cases isa <;> decide +kernel

theorem empty : (dest isa).apply δ [] = (nothing isa).apply (params isa δ) := by cases isa <;> lem_rfl

theorem cons :
    (dest isa).apply δ (y :: xs) = (just isa).apply (params isa δ) ((value isa).apply δ [] y xs) :=
  by cases isa <;> lem_rfl

theorem public_value : (dest isa).apply δ = result isa δ := by
  funext l
  cases l with
  | nil => exact empty isa δ
  | cons x l =>
    exact (cons isa δ x l).trans (congrArg ((just isa).apply (params isa δ))
      (congrFun (congrFun (congrFun (linked isa δ) []) x) l))

theorem snoc : (dest isa).apply δ (xs ++ [y]) = (just isa).apply (params isa δ) (xs, y) := by
  rw [public_value]
  cases xs with
  | nil => rfl
  | cons x l =>
    change (just isa).apply (params isa δ) (expected [] x (l ++ [y])) = _
    have h : expected [] x (l ++ [y]) = (x :: l, y) := by
      unfold expected
      rw [List.reverse_nil, List.nil_append, ← List.cons_append]
      simp only [List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    exact congrArg ((just isa).apply (params isa δ)) h

theorem wrapper_eq : @Term.value _ (types isa) _ _ (runtime isa) (publicBody isa) δ = (dest isa).apply δ :=
  by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.Spine.DestInit.Proofs
