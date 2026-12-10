module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Proofs
variable {α β : Type}

theorem last_eq (bad : α) (l : List α) (h : l ≠ []) : last bad l = l.getLast h := by
  induction l with
  | nil => contradiction
  | cons x xs ih => cases xs <;> simp_all [last]

theorem init_eq (bad l : List α) (h : l ≠ []) : init bad l = l.dropLast := by
  induction l with
  | nil => contradiction
  | cons x xs ih => cases xs <;> simp_all [init]

theorem el_eq (hd : List α → α) (hh : ∀ x xs, hd (x :: xs) = x)
    (n : Nat) (l : List α) (h : n < l.length) : el hd n l = l[n] := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons x xs => exact hh x xs
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons x xs => exact ih xs (by simpa using h)

theorem zip_exact (bad : List (α × β)) (l : List α) (r : List β) :
    zipSameLength bad l r = l.zip r ++ (if l.length = r.length then [] else bad) := by
  induction l generalizing r with
  | nil => cases r <;> simp [zipSameLength]
  | cons x xs ih => cases r <;> simp [zipSameLength, ih]

end Silmaril.Logic.Lem.Library.Lists.Extra.Proofs
