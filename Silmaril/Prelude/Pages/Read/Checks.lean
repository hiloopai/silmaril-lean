module

import Silmaril.Prelude.Pages.Read.Thms

namespace Silmaril.PageRead

-- A single recorded page need not come with the preceding page.
private def secondOnly : PageRead := fun p => if p = 2 then some [8, 9] else none

example : Consistent 2 secondOnly := by
  apply consistent_of_success
  intro p bs h
  by_cases hp : p = 2
  · simp [secondOnly, hp] at h
    simp [hp, ← h]
  · simp [secondOnly, hp] at h

example (count : Nat) : ¬ HasCount secondOnly count := by
  intro h
  have two := (h 2).mp rfl
  have one := (h 1).mpr (by omega)
  contradiction

-- Positivity is required only on success.
example : Consistent 0 (fun _ => none) :=
  consistent_of_success (by simp)

end Silmaril.PageRead
