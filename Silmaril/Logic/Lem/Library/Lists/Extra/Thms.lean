module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Extra

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra
variable {α β : Type}

theorem head_eq (bad : α) (l : List α) (h : l ≠ []) : head bad l = l.head h := by
  cases l <;> first | contradiction | rfl

theorem tail_eq (bad l : List α) (h : l ≠ []) : tail bad l = l.tail := by cases l <;> simp_all [tail]

theorem last_eq (bad : α) (l : List α) (h : l ≠ []) : last bad l = l.getLast h :=
  Proofs.last_eq bad l h

theorem init_eq (bad l : List α) (h : l ≠ []) : init bad l = l.dropLast :=
  Proofs.init_eq bad l h

theorem nth_eq (bad : α) (l : List α) (n : Nat) (h : n < l.length) : nth bad l n = l[n] := by
  simp [nth, List.getElem?_eq_getElem h]

theorem el_eq (hd : List α → α) (hh : ∀ x xs, hd (x :: xs) = x)
    (n : Nat) (l : List α) (h : n < l.length) : el hd n l = l[n] :=
  Proofs.el_eq hd hh n l h

theorem nth_hol (bad : α) (hd : List α → α) (hh : ∀ x xs, hd (x :: xs) = x)
    (l : List α) (n : Nat) (h : n < l.length) : nth bad l n = el hd n l :=
  (nth_eq bad l n h).trans (el_eq hd hh n l h).symm

theorem zip_exact (bad : List (α × β)) (l : List α) (r : List β) :
    zipSameLength bad l r = l.zip r ++ (if l.length = r.length then [] else bad) :=
  Proofs.zip_exact bad l r

theorem zip_iff (bad : List (α × β)) (l : List α) (r : List β) :
    zipSameLength bad l r = l.zip r ↔ l.length = r.length ∨ bad = [] := by
  rw [zip_exact]
  by_cases h : l.length = r.length <;> simp [h]

/-- The existing prover interpretation chooses the empty list at list result types. -/
theorem nil_failure (base : Core.TypeModel) (a : HOL.Pointed)
    (message : @Core.Val _ (Scalar.types base) (fun _ : Fin 1 => Core.listCarrier a) Scalar.string) :
    Scalar.model base _ .failwith (fun _ => Core.listCarrier a) message = [] := rfl

theorem tail_nil_failure (l : List α) : tail [] l = l.tail := by cases l <;> rfl

theorem init_nil_failure (l : List α) : init [] l = l.dropLast := by
  by_cases h : l = []
  · subst l; rfl
  · exact init_eq [] l h

theorem zip_nil_failure (l : List α) (r : List β) : zipSameLength [] l r = l.zip r :=
  (zip_iff [] l r).mpr (.inr rfl)

/-- Out-of-bounds agreement can fail with admissible but distinct choices. -/
theorem no_free_choice : nth true [false] 7 ≠ el (head false) 7 [false] := by decide

end Silmaril.Logic.Lem.Library.Lists.Extra
