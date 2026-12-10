module

public import Silmaril.Logic.Lem.NameRestriction.Rule

public section

namespace Silmaril.Logic.Lem.NameRestriction.Proofs

private theorem chars (p : Char → Bool) (xs : List Char) : ∀ c ∈ xs.takeWhile p, p c := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp_all

theorem sound {s r} (h : atom? s = some r) : Atom s r := by
  have ok := chars letter s
  rw [← List.takeWhile_append_dropWhile (p := letter) (l := s)]
  unfold atom? at h
  dsimp only at h
  generalize s.takeWhile letter = text at *
  generalize s.dropWhile letter = suffix at *
  split at h
  · cases h; rw [List.append_nil]; exact .plain ok
  · cases h; exact .wildcard ok
  · cases h; exact .whole ok
  · split at h
    · cases h
    · rename_i hn
      cases h; exact .repeatLast ok (by simpa using hn)
  · rename_i tail
    split at h
    · rename_i eq
      cases h
      have parse := Atom.suffix (chars letter tail)
      rw [← eq.2, List.takeWhile_append_dropWhile] at parse
      simpa [eq.1] using parse
    · cases h
  · rename_i tail
    split at h
    · rename_i eq
      cases h
      have parse := Atom.indexed ok (chars classChar tail)
      rw [← eq, List.takeWhile_append_dropWhile] at parse
      exact parse
    · cases h
  · cases h

theorem complete {s r} (h : Atom s r) : atom? s = some r := by
  unfold atom?
  cases h with
  | plain h =>
    have get := List.takeWhile_append_of_pos (l₂ := []) h
    have rest := List.dropWhile_append_of_pos (l₂ := []) h
    simp at get rest
    simp only [get, rest]
  | wildcard h | whole h =>
    rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp [letter]
  | repeatLast h nonempty =>
    rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp [letter, nonempty]
  | suffix h =>
    simp only [List.takeWhile_cons, List.dropWhile_cons, show letter '.' = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp [letter]
  | indexed h h' =>
    rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
    simp only [List.takeWhile_cons, List.dropWhile_cons, show letter '[' = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.takeWhile_append_of_pos h', List.dropWhile_append_of_pos h']
    simp [letter, classChar]

theorem parses_iff {ps r} : alternatives? ps = some r ↔ Parses ps r := by
  constructor
  · intro eq
    induction ps generalizing r with
    | nil => cases eq
    | cons a bs ih =>
      cases bs with
      | nil => exact .one (sound eq)
      | cons b cs =>
        rw [alternatives?] at eq
        cases ha : atom? a <;> cases hb : alternatives? (b :: cs) <;> rw [ha, hb] at eq <;> cases eq
        exact .more (sound ha) (ih hb)
  · intro h
    induction h with
    | one p => exact complete p
    | more p _ ih => rw [alternatives?, complete p, ih]; rfl

end Silmaril.Logic.Lem.NameRestriction.Proofs
