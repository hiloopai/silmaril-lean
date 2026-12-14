module

import Silmaril.Calculi.Forth.Effects.Success.Thms
meta import Silmaril.Calculi.Forth.Effects.Defs

/-! # Inversion and exact execution costs with nested calls -/

namespace Silmaril.Calculi.Forth.Effects

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {xs ys : Code A N P} {n : Nat} {s t : Store A W}

-- A split for induction on the cost, even with recursive words.
example (hx : xs ≠ []) (hy : ys ≠ []) (h : Succeeds rules rel n (xs ++ ys) s t) :
    ∃ i j u, i < n ∧ j < n ∧ Succeeds rules rel i xs s u ∧ Succeeds rules rel j ys u t := by
  obtain ⟨i, j, u, l, r, cost⟩ := succeeds_append_iff.mp h
  have := l.one_lt hx; have := r.one_lt hy
  exact ⟨i, j, u, by omega, by omega, l, r⟩

example {name : N} (missing : rules.dict name = none) :
    ¬ Succeeds rules rel n (.call name :: xs) s t := by
  intro h
  obtain ⟨_, _, _, _, found, _⟩ := succeeds_call_iff.mp h
  rw [missing] at found; cases found

private meta def nested : Rules Nat String Unit where
  dict name := lookup name [("yes", [.call "tick"]), ("tick", [.prim ()])]
  test := (· != 0)

private meta def tick : Handler Nat Unit Nat :=
  fun _ st => .ok ⟨st.world :: st.stack, st.world + 1⟩

private meta def choose : Code Nat String Unit := [.branch "yes" "absent"]
private meta def next : Code Nat String Unit := [.prim ()]

-- The selected body costs four steps. Branch with empty tail costs 3 + 4 + 1.
#guard run nested tick 8 (.start choose [1] 9) = .inl (.ok ⟨[9], 10⟩)
#guard run nested tick 2 (.start next [9] 10) = .inl (.ok ⟨[10, 9], 11⟩)

-- Concatenation costs 8 + 2 - 1. The last step halts.
#guard run nested tick 8 (.start (choose ++ next) [1] 9) = .inr (.start [] [10, 9] 11)
#guard run nested tick 9 (.start (choose ++ next) [1] 9) = .inl (.ok ⟨[10, 9], 11⟩)

-- The missing target faults after consuming the flag. Neither tick runs.
#guard run nested tick 9 (.start (choose ++ next) [0] 9) = .inl (.error .unknown ⟨[], 9⟩)

end Silmaril.Calculi.Forth.Effects
