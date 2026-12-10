module

public import Silmaril.Logic.Lem.NameRestriction.Rule

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs

private theorem chars (xs : List Char) : ∀ c ∈ xs.takeWhile letter, letter c := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : letter x <;> simp_all

theorem sound {s r} (h : rule? s = some r) : Parses s.toList r := by
  have ok := chars s.toList
  rw [← List.takeWhile_append_dropWhile (p := letter) (l := s.toList)]
  unfold rule? at h
  dsimp only at h
  generalize s.toList.takeWhile letter = text at *
  generalize s.toList.dropWhile letter = suffix at *
  split at h
  · cases h; rw [List.append_nil]; exact .plain ok
  · cases h; exact .wildcard ok
  · cases h; exact .whole ok
  · cases h; exact .indexed ok
  · split at h
    · cases h
    · rename_i hn
      cases h; exact .repeatLast ok (by simpa using hn)
  · cases h

theorem complete {s r} (h : Parses s r) : rule? (String.ofList s) = some r := by
  unfold rule?
  simp only [String.toList_ofList]
  cases h with
  | plain h =>
    have get := List.takeWhile_append_of_pos (l₂ := []) h
    have rest := List.dropWhile_append_of_pos (l₂ := []) h
    simp at get rest
    simp only [get, rest]
  | wildcard h | whole h | indexed h =>
    rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp [letter]
  | repeatLast h nonempty =>
    rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp [letter, nonempty]

end Silmaril.Logic.Lem.NameRestriction.Proofs
