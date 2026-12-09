module

public import Silmaril.Computability.CounterMachine.Two.Macros.Defs

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two.Macros

open Silmaril.Computability.CounterMachine.Two
open Silmaril.Computability.CounterMachine.Two.Macros

variable {Q : Type} {m : Machine Q}

/-! ## Chaining exact runs -/

theorem runFrom_one (c : Config Q) : m.runFrom 1 c = m.step c := by
  rw [Machine.runFrom_succ]
  cases m.step c <;> rfl

/-- Exact runs compose, and their instruction counts add. -/
theorem runFrom_trans {i j : Nat} {source middle final : Config Q}
    (first : m.runFrom i source = some middle)
    (second : m.runFrom j middle = some final) :
    m.runFrom (i + j) source = some final := by
  rw [Machine.runFrom_add, first]
  exact second

/-! ## Exchanging the two counters

The swap commutes with `step`, so it is an instance of the simulation transfer of
`CounterMachine.Thms` and carries exact runs across. -/

theorem step_swapMachine (m : Machine Q) (c : Config Q) :
    (swapMachine m).step (swapConfig c) = (m.step c).map swapConfig := by
  cases hi : m.transition c.state with
  | incA target => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi]
  | incB target => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi]
  | decAOrJump positive zero =>
    cases hv : c.a with
    | zero => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi, hv]
    | succ v => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi, hv]
  | decBOrJump positive zero =>
    cases hv : c.b with
    | zero => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi, hv]
    | succ v => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi, hv]
  | halt => simp [Machine.step, swapMachine, swapConfig, swapInstruction, hi]

theorem runFrom_swapMachine (m : Machine Q) (n : Nat) (c : Config Q) :
    (swapMachine m).runFrom n (swapConfig c) = (m.runFrom n c).map swapConfig :=
  Silmaril.Computability.CounterMachine.Dynamics.iterate_map (step_swapMachine m) n c

/-- An exact run of `m` is an exact run of the swapped machine on swapped counters. -/
theorem runFrom_swap {n : Nat} {entry exit : Q} {a b a' b' : Nat}
    (h : m.runFrom n ⟨entry, a, b⟩ = some ⟨exit, a', b'⟩) :
    (swapMachine m).runFrom n ⟨entry, b, a⟩ = some ⟨exit, b', a'⟩ := by
  have hmap := runFrom_swapMachine m n ⟨entry, a, b⟩
  rw [h] at hmap
  exact hmap

/-- And back again. -/
theorem runFrom_of_swap {n : Nat} {entry exit : Q} {a b a' b' : Nat}
    (h : (swapMachine m).runFrom n ⟨entry, b, a⟩ = some ⟨exit, b', a'⟩) :
    m.runFrom n ⟨entry, a, b⟩ = some ⟨exit, a', b'⟩ := by
  have hmap := runFrom_swapMachine m n ⟨entry, a, b⟩
  simp only [swapConfig] at hmap
  rw [h] at hmap
  cases hrun : m.runFrom n ⟨entry, a, b⟩ with
  | none => rw [hrun] at hmap; exact absurd hmap (by simp)
  | some reached =>
    rw [hrun] at hmap
    have := Option.some.inj hmap
    obtain ⟨state, left, right⟩ := reached
    simp only [swapConfig, Config.mk.injEq] at this
    obtain ⟨hstate, hleft, hright⟩ := this
    rw [hstate, hleft, hright]

end Silmaril.Proofs.Computability.CounterMachine.Two.Macros
