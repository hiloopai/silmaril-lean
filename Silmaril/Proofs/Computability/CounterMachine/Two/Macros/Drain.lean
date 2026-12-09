module

public import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.Basic

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two.Macros

open Silmaril.Computability.CounterMachine.Two
open Silmaril.Computability.CounterMachine.Two.Macros

variable {Q : Type} {m : Machine Q} {d : Nat}

/-! ## Draining a counter -/

/-- `DrainA` empties counter `a` and adds `d` to counter `b` per unit removed, in
exactly `drainCost d a` instructions. -/
theorem drainA_runs (l : DrainA m d) (a b : Nat) :
    m.runFrom (drainCost d a) ⟨l.loop, a, b⟩ = some ⟨l.exit, 0, b + d * a⟩ := by
  induction a generalizing b with
  | zero =>
    have hcost : drainCost d 0 = 1 := by simp [drainCost]
    rw [hcost, runFrom_one]
    simp [Machine.step, l.loop_spec]
  | succ a ih =>
    have hcost : drainCost d (a + 1) = 1 + (d + drainCost d a) := by
      simp only [drainCost, Nat.succ_mul]
      omega
    have hvalue : b + d * (a + 1) = b + d + d * a := by
      rw [Nat.mul_succ]
      omega
    rw [hcost, hvalue]
    refine runFrom_trans ?_ (runFrom_trans (l.push_spec a b) (ih (b + d)))
    rw [runFrom_one]
    simp [Machine.step, l.loop_spec]

/-- The mirrored layout is the unmirrored layout of the machine with its counters
exchanged, so `DrainB` needs no separate induction. -/
def swappedDrainB (l : DrainB m d) : DrainA (swapMachine m) d where
  loop := l.loop
  push := l.push
  exit := l.exit
  loop_spec := by simp [swapMachine, l.loop_spec, swapInstruction]
  push_spec := fun a b => runFrom_swap (l.push_spec b a)

/-- `DrainB` empties counter `b` and adds `d` to counter `a` per unit removed, in
exactly `drainCost d b` instructions. -/
theorem drainB_runs (l : DrainB m d) (a b : Nat) :
    m.runFrom (drainCost d b) ⟨l.loop, a, b⟩ = some ⟨l.exit, a + d * b, 0⟩ :=
  runFrom_of_swap (drainA_runs (swappedDrainB l) b a)

/-! ## Multiplication by a fixed constant -/

/-- `Mul m k` multiplies counter `a` by `k` and accumulates into whatever counter `b`
already held, leaving the scratch counter empty, in exactly `mulCost k a b`
instructions. -/
theorem mul_runs {k : Nat} (l : Mul m k) (a b : Nat) :
    m.runFrom (mulCost k a b) ⟨l.drain.loop, a, b⟩ = some ⟨l.move.exit, b + k * a, 0⟩ := by
  have first : m.runFrom (drainCost k a) ⟨l.drain.loop, a, b⟩
      = some ⟨l.move.loop, 0, b + k * a⟩ := by
    rw [← l.link]
    exact drainA_runs l.drain a b
  have second := drainB_runs l.move 0 (b + k * a)
  rw [mulCost]
  refine runFrom_trans first ?_
  simpa using second

/-- Entered with an empty scratch counter, `Mul m k` is exactly multiplication by the
fixed constant `k`: `(a, 0) ↦ (k * a, 0)`. -/
theorem mul_runs_of_empty {k : Nat} (l : Mul m k) (a : Nat) :
    m.runFrom (mulCost k a 0) ⟨l.drain.loop, a, 0⟩ = some ⟨l.move.exit, k * a, 0⟩ := by
  simpa using mul_runs l a 0

end Silmaril.Proofs.Computability.CounterMachine.Two.Macros
