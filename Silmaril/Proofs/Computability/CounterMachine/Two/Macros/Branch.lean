module

public import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.Instances

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two.Macros

open Silmaril.Computability.CounterMachine.Two
open Silmaril.Computability.CounterMachine.Two.Macros

variable {Q : Type} {m : Machine Q} {d : Nat}

/-! ## Branching on divisibility

The division hands over to one of two paths. On a zero remainder the quotient is moved
back into counter `a`; otherwise counter `a` is rebuilt as `d * (a / d) + a % d`, which
is `a` again, so the failed division leaves no trace. -/

/-- A counter divisible by `d` is divided, and the quotient is in counter `a`. -/
theorem divBranch_positive (l : DivBranch m d) (hd : 0 < d) (a : Nat) (hdvd : d ∣ a) :
    m.runFrom (divisibleCost d a) ⟨l.core.test 0, a, 0⟩ = some ⟨l.positive, a / d, 0⟩ := by
  have hmod : a % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hdivide : m.runFrom (divModCost d a) ⟨l.core.test 0, a, 0⟩
      = some ⟨l.quotient.loop, 0, a / d⟩ := by
    have h := divMod_runs l.core hd a 0
    rw [hmod, l.quotient_loop] at h
    simpa using h
  have hmove := drainB_runs l.quotient 0 (a / d)
  rw [divisibleCost]
  refine runFrom_trans hdivide ?_
  rw [l.quotient_exit] at hmove
  simpa using hmove

/-- A counter not divisible by `d` comes back unchanged. -/
theorem divBranch_negative (l : DivBranch m d) (hd : 0 < d) (a : Nat) (hdvd : ¬ d ∣ a) :
    m.runFrom (indivisibleCost d a) ⟨l.core.test 0, a, 0⟩ = some ⟨l.negative, a, 0⟩ := by
  have hmod : 0 < a % d := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
  have hlt : a % d < d := Nat.mod_lt _ hd
  have hdivide : m.runFrom (divModCost d a) ⟨l.core.test 0, a, 0⟩
      = some ⟨(l.restore (a % d) hmod hlt).loop, 0, a / d⟩ := by
    have h := divMod_runs l.core hd a 0
    rw [l.restore_loop (a % d) hmod hlt] at h
    simpa using h
  have hrebuild := drainB_runs (l.restore (a % d) hmod hlt) 0 (a / d)
  rw [l.restore_exit (a % d) hmod hlt] at hrebuild
  have hremainder := l.remainder_spec (a % d) hmod hlt (d * (a / d)) 0
  have hvalue : d * (a / d) + a % d = a := Nat.div_add_mod a d
  rw [hvalue] at hremainder
  rw [indivisibleCost]
  refine runFrom_trans (runFrom_trans hdivide ?_) hremainder
  simpa using hrebuild

/-! ## The standalone branch machine carries the layout -/

theorem branchMachine_push (n : Nat) (r : Fin (n + 1)) :
    ∀ j (h : j < n + 1) a b,
      (branchMachine n).runFrom (j + 1) ⟨.push r ⟨j, h⟩, a, b⟩
        = some ⟨.restore r, a + (j + 1), b⟩ := by
  intro j
  induction j with
  | zero =>
    intro h a b
    rw [runFrom_one]
    simp [Machine.step, branchMachine]
  | succ j ih =>
    intro h a b
    have hstep : (branchMachine n).step ⟨.push r ⟨j + 1, h⟩, a, b⟩
        = some ⟨.push r ⟨j, by omega⟩, a + 1, b⟩ := by
      simp [Machine.step, branchMachine]
    have hrest := ih (by omega) (a + 1) b
    have hvalue : a + 1 + (j + 1) = a + (1 + (j + 1)) := by omega
    rw [hvalue] at hrest
    rw [show j + 1 + 1 = 1 + (j + 1) from by omega]
    refine runFrom_trans ?_ hrest
    rw [runFrom_one]
    exact hstep

theorem branchMachine_add (n : Nat) (r : Fin (n + 1)) :
    ∀ j (h : j < n + 1) a b,
      (branchMachine n).runFrom (j + 1) ⟨.add r ⟨j, h⟩, a, b⟩
        = some ⟨.indivisible, a + (j + 1), b⟩ := by
  intro j
  induction j with
  | zero =>
    intro h a b
    rw [runFrom_one]
    simp [Machine.step, branchMachine]
  | succ j ih =>
    intro h a b
    have hstep : (branchMachine n).step ⟨.add r ⟨j + 1, h⟩, a, b⟩
        = some ⟨.add r ⟨j, by omega⟩, a + 1, b⟩ := by
      simp [Machine.step, branchMachine]
    have hrest := ih (by omega) (a + 1) b
    have hvalue : a + 1 + (j + 1) = a + (1 + (j + 1)) := by omega
    rw [hvalue] at hrest
    rw [show j + 1 + 1 = 1 + (j + 1) from by omega]
    refine runFrom_trans ?_ hrest
    rw [runFrom_one]
    exact hstep

/-- The division part of `branchMachine n`. -/
def branchDivModLayout (n : Nat) : DivMod (branchMachine n) (n + 1) where
  test r := .test (index n r)
  tick := .tick
  stop r := .restore (index n r)
  test_spec := by
    intro r h
    rw [index_eq n r (by omega), index_eq n (r + 1) (by omega)]
    simp [branchMachine, show r ≠ n from by omega]
  test_last := by
    intro r h
    rw [index_eq n r (by omega)]
    simp [branchMachine]
    omega
  tick_spec := by
    simp [branchMachine, index]

/-- The zero-remainder path of `branchMachine n` moves the quotient into counter `a`. -/
def branchQuotientLayout (n : Nat) : DrainB (branchMachine n) 1 where
  loop := .restore (index n 0)
  push := .push (index n 0) (index n 0)
  exit := .divisible
  loop_spec := by simp [branchMachine, index]
  push_spec := fun a b => by
    rw [runFrom_one]
    simp [Machine.step, branchMachine, index]

/-- A nonzero-remainder path of `branchMachine n` rebuilds `n + 1` per quotient
unit. -/
def branchRestoreLayout (n r : Nat) (hpos : 0 < r) (hlt : r < n + 1) :
    DrainB (branchMachine n) (n + 1) where
  loop := .restore (index n r)
  push := .push (index n r) (Fin.last n)
  exit := .add (index n r) (index n (r - 1))
  loop_spec := by
    rw [index_eq n r hlt, index_eq n (r - 1) (by omega)]
    simp [branchMachine, show r ≠ 0 from by omega]
  push_spec := fun a b => by
    have h := branchMachine_push n (index n r) n (Nat.lt_succ_self n) a b
    simpa [Fin.last] using h

/-- `branchMachine n` carries the divisibility branch for the divisor `n + 1`. -/
def branchLayout (n : Nat) : DivBranch (branchMachine n) (n + 1) where
  core := branchDivModLayout n
  positive := .divisible
  negative := .indivisible
  quotient := branchQuotientLayout n
  quotient_loop := rfl
  quotient_exit := rfl
  restore r hpos hlt := branchRestoreLayout n r hpos hlt
  restore_loop := fun _ _ _ => rfl
  remainder r := .add (index n r) (index n (r - 1))
  restore_exit := fun _ _ _ => rfl
  remainder_spec := by
    intro r hpos hlt a b
    have h := branchMachine_add n (index n r) (r - 1) (by omega) a b
    rw [index_eq n (r - 1) (by omega)] at *
    have hcount : r - 1 + 1 = r := by omega
    rw [hcount] at h
    exact h

/-- Running `branchMachine n` on a counter divisible by `n + 1`: it halts holding the
quotient. -/
theorem branchMachine_positive (n a : Nat) (hdvd : (n + 1) ∣ a) :
    (branchMachine n).runFrom (divisibleCost (n + 1) a) ⟨.test (index n 0), a, 0⟩
      = some ⟨.divisible, a / (n + 1), 0⟩ :=
  divBranch_positive (branchLayout n) (Nat.succ_pos n) a hdvd

/-- Running `branchMachine n` on a counter not divisible by `n + 1`: it halts holding
that same counter value. -/
theorem branchMachine_negative (n a : Nat) (hdvd : ¬ (n + 1) ∣ a) :
    (branchMachine n).runFrom (indivisibleCost (n + 1) a) ⟨.test (index n 0), a, 0⟩
      = some ⟨.indivisible, a, 0⟩ :=
  divBranch_negative (branchLayout n) (Nat.succ_pos n) a hdvd

end Silmaril.Proofs.Computability.CounterMachine.Two.Macros
