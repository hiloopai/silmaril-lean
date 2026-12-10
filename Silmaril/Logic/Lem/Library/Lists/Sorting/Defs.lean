module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Chain

/-! # Equations for the selected Lem, HOL4 and Isabelle sorting algorithms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting
variable {α : Type} (p : α → α → Bool)

abbrev R (x y : α) := p x y = true

/-- Both Lem isSortedBy and HOL4 SORTED test adjacent elements. -/
def isSortedBy : List α → Bool
  | [] | [_] => true
  | x :: y :: xs => p x y && isSortedBy (y :: xs)

/-- Lem keeps an old head when p head new. Isabelle's
insert_sort_insert_by is orderedInsert (R p), with the arguments exchanged. -/
def insertBy := List.orderedInsert (fun e x => ¬ R p x e)

def insertSortBy (xs : List α) := xs.foldl (fun acc e => insertBy p e acc) []

/-- HOL4 PART accumulates the two subsequences in reverse order. -/
def part (f : α → Bool) : List α → List α → List α → List α × List α
  | [], a, b => (a, b)
  | x :: xs, a, b => if f x then part f xs (x :: a) b else part f xs a (x :: b)

def lower (x : α) (xs : List α) := xs.reverse.filter fun y => p y x

def upper (x : α) (xs : List α) := xs.reverse.filter fun y => !p y x

/-- The recursive calls use the two reversed subsequences from PARTITION. -/
def qsort : List α → List α
  | [] => []
  | x :: xs =>
    qsort (lower p x xs) ++ x :: qsort (upper p x xs)
termination_by l => l.length
decreasing_by
  all_goals simp only [lower, upper, List.length_cons]
  all_goals exact Nat.lt_succ_of_le ((List.length_filter_le _ xs.reverse).trans_eq List.length_reverse)

end Silmaril.Logic.Lem.Library.Lists.Sorting
