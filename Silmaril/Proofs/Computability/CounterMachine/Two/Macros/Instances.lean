module

public import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.Drain
public import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.DivMod

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two.Macros

open Silmaril.Computability.CounterMachine.Two
open Silmaril.Computability.CounterMachine.Two.Macros

/-! ## The standalone multiply machine carries both layouts -/

theorem mulMachine_push (n : Nat) :
    ∀ j (h : j < n + 1) a b,
      (mulMachine n).runFrom (j + 1) ⟨.push ⟨j, h⟩, a, b⟩
        = some ⟨.drain, a, b + (j + 1)⟩ := by
  intro j
  induction j with
  | zero =>
    intro h a b
    rw [runFrom_one]
    simp [Machine.step, mulMachine]
  | succ j ih =>
    intro h a b
    have hstep : (mulMachine n).step ⟨.push ⟨j + 1, h⟩, a, b⟩
        = some ⟨.push ⟨j, by omega⟩, a, b + 1⟩ := by
      simp [Machine.step, mulMachine]
    have hrest := ih (by omega) a (b + 1)
    have hvalue : b + 1 + (j + 1) = b + (1 + (j + 1)) := by omega
    rw [hvalue] at hrest
    rw [show j + 1 + 1 = 1 + (j + 1) from by omega]
    refine runFrom_trans ?_ hrest
    rw [runFrom_one]
    exact hstep

/-- The first phase of `mulMachine n` is the drain macro for the constant `n + 1`. -/
def drainLayout (n : Nat) : DrainA (mulMachine n) (n + 1) where
  loop := .drain
  push := .push (Fin.last n)
  exit := .move
  loop_spec := rfl
  push_spec := fun a b => mulMachine_push n n (Nat.lt_succ_self n) a b

/-- The second phase of `mulMachine n` moves counter `b` back into counter `a`. -/
def moveLayout (n : Nat) : DrainB (mulMachine n) 1 where
  loop := .move
  push := .bump
  exit := .done
  loop_spec := rfl
  push_spec := fun a b => by
    rw [runFrom_one]
    simp [Machine.step, mulMachine]

/-- The two phases together multiply counter `a` by `n + 1`. -/
def mulLayout (n : Nat) : Mul (mulMachine n) (n + 1) where
  drain := drainLayout n
  move := moveLayout n
  link := rfl

/-- Running `mulMachine n` on `(a, b)`: counter `a` empties into counter `b` at `n + 1`
per unit. -/
theorem mulMachine_drain_runs (n a b : Nat) :
    (mulMachine n).runFrom (drainCost (n + 1) a) ⟨.drain, a, b⟩
      = some ⟨.move, 0, b + (n + 1) * a⟩ :=
  drainA_runs (drainLayout n) a b

/-- Running `mulMachine n` from an empty scratch counter multiplies counter `a` by
`n + 1` and restores the scratch counter. -/
theorem mulMachine_runs (n a : Nat) :
    (mulMachine n).runFrom (mulCost (n + 1) a 0) ⟨.drain, a, 0⟩
      = some ⟨.done, (n + 1) * a, 0⟩ :=
  mul_runs_of_empty (mulLayout n) a

/-! ## The standalone division machine carries the division layout -/

theorem index_eq (n r : Nat) (h : r < n + 1) : index n r = ⟨r, h⟩ := by
  simp [index, Nat.mod_eq_of_lt h]

/-- The standalone division machine for the divisor `n + 1`, as a `DivMod` layout. -/
def divModLayout (n : Nat) : DivMod (divModMachine n) (n + 1) where
  test r := .test (index n r)
  tick := .tick
  stop r := .stop (index n r)
  test_spec := by
    intro r h
    rw [index_eq n r (by omega), index_eq n (r + 1) (by omega)]
    simp [divModMachine, show r ≠ n from by omega]
  test_last := by
    intro r h
    rw [index_eq n r (by omega)]
    simp [divModMachine]
    omega
  tick_spec := by
    simp [divModMachine, index]

/-- Running the standalone division machine on `(a, b)`: the quotient joins counter
`b`, counter `a` empties, and the halting state names the remainder. -/
theorem divModMachine_runs (n a b : Nat) :
    (divModMachine n).runFrom (divModCost (n + 1) a) ⟨.test (index n 0), a, b⟩
      = some ⟨.stop (index n (a % (n + 1))), 0, b + a / (n + 1)⟩ :=
  divModRuns n a b
where
  divModRuns (n a b : Nat) := divMod_runs (divModLayout n) (Nat.succ_pos n) a b

end Silmaril.Proofs.Computability.CounterMachine.Two.Macros
