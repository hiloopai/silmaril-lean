module

public import Silmaril.Computability.CounterMachine.Thms
public import Silmaril.Computability.CounterMachine.Two.Thms
public meta import Silmaril.Computability.CounterMachine.Defs
public meta import Silmaril.Computability.CounterMachine.Two.Defs

/-!
# Concrete counter machines

Three two-counter machines — clear a counter, add one counter into the other, and a
machine that never halts — with their exact first-halt times proved, and one
three-counter machine whose behaviour is checked by running it.

The addition machine is also read in the general `k`-counter model through the bridge of
`Two.Thms`, which is what the bridge is for: prove in the presentation that is easy to
compute with, then transport.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine.Examples

/-! ## Clear a counter -/

/-- Subtract one from `a` until it is empty, then halt. -/
def clear : Two.Machine (Fin 2) where
  start := 0
  transition := fun
    | 0 => .decAOrJump 0 1
    | 1 => .halt

theorem clear_run (a b : Nat) : clear.runFrom a ⟨0, a, b⟩ = some ⟨0, 0, b⟩ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Two.Machine.runFrom_succ]
    exact ih

/-- Clearing a counter holding `a` takes `a` decrements, one zero branch and the halt. -/
theorem clear_firstHalt (a b : Nat) : clear.FirstHalt a b (a + 2) :=
  (clear.firstHalt_succ_iff a b (a + 1)).2
    ⟨⟨1, 0, b⟩, by
      show clear.runFrom (a + 1) ⟨0, a, b⟩ = some ⟨1, 0, b⟩
      rw [Two.Machine.runFrom_succ_last, clear_run]
      rfl, rfl⟩

#guard clear.haltWithin 3 0 10 = some 5
#guard clear.haltWithin 0 7 10 = some 2
#guard clear.haltWithin 9 0 10 = none
#guard clear.run 3 0 4 = some ⟨1, 0, 0⟩

/-! ## Add one counter into the other -/

/-- Drain `b` into `a`: the machine halts with `a + b` in `a` and `b` empty. -/
def add : Two.Machine (Fin 3) where
  start := 0
  transition := fun
    | 0 => .decBOrJump 1 2
    | 1 => .incA 0
    | 2 => .halt

/-- One decrement of `b` followed by one increment of `a`. -/
theorem add_step_pair (a b : Nat) : add.runFrom 2 ⟨0, a, b + 1⟩ = some ⟨0, a + 1, b⟩ := rfl

theorem add_run (a b : Nat) : add.runFrom (2 * b) ⟨0, a, b⟩ = some ⟨0, a + b, 0⟩ := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have hsplit : 2 * (b + 1) = 2 + 2 * b := by omega
    have hcount : a + 1 + b = a + (b + 1) := by omega
    rw [hsplit, Two.Machine.runFrom_add, add_step_pair]
    show add.runFrom (2 * b) ⟨0, a + 1, b⟩ = some ⟨0, a + (b + 1), 0⟩
    rw [ih, hcount]

theorem add_haltsWith (a b : Nat) : add.HaltsWithFrom (add.initial a b) ⟨2, a + b, 0⟩ :=
  ⟨2 * b + 1, by
    show add.runFrom (2 * b + 1) ⟨0, a, b⟩ = some ⟨2, a + b, 0⟩
    rw [Two.Machine.runFrom_succ_last, add_run]
    rfl, rfl⟩

/-- Draining `b` costs one decrement and one increment per unit, then a zero branch and
the halt. -/
theorem add_firstHalt (a b : Nat) : add.FirstHalt a b (2 * b + 2) :=
  (add.firstHalt_succ_iff a b (2 * b + 1)).2
    ⟨⟨2, a + b, 0⟩, by
      show add.runFrom (2 * b + 1) ⟨0, a, b⟩ = some ⟨2, a + b, 0⟩
      rw [Two.Machine.runFrom_succ_last, add_run]
      rfl, rfl⟩

/-- The addition machine read in the general `k = 2` model: same first-halt time. -/
theorem add_general_firstHalt (a b : Nat) :
    add.toGeneral.FirstHalt (Two.counters a b) (2 * b + 2) :=
  (Two.Machine.firstHalt_toGeneral add a b (2 * b + 2)).2 (add_firstHalt a b)

/-- The general model's `Computes`: the machine computes addition in counter `0`. -/
theorem add_general_computes (a b : Nat) :
    add.toGeneral.Computes 0 (Two.counters a b) (a + b) :=
  ⟨(⟨2, a + b, 0⟩ : Two.Config (Fin 3)).toGeneral,
    (Two.Machine.haltsWithFrom_toGeneral add (add.initial a b) ⟨2, a + b, 0⟩).2
      (add_haltsWith a b),
    rfl⟩

/-- The partial halt-time function agrees across the bridge. -/
theorem add_general_haltTime (a b : Nat) :
    add.toGeneral.haltTime (Two.counters a b) = add.haltTime a b :=
  Two.Machine.haltTime_toGeneral add a b

#guard add.haltWithin 2 3 20 = some 8
#guard add.haltWithin 2 3 7 = none
#guard add.run 2 3 7 = some ⟨2, 5, 0⟩
#guard add.run 2 3 8 = none
#guard add.haltWithin 0 0 5 = some 2

/-! ## A machine that never halts -/

/-- Increment `a` forever. -/
def loop : Two.Machine (Fin 1) where
  start := 0
  transition := fun _ => .incA 0

theorem loop_step (c : Two.Config (Fin 1)) : loop.step c = some ⟨0, c.a + 1, c.b⟩ := rfl

theorem loop_not_firstHalt (a b n : Nat) : ¬ loop.FirstHalt a b n := by
  cases n with
  | zero => exact loop.not_firstHalt_zero a b
  | succ n =>
    rintro ⟨last, _, hStop⟩
    rw [loop_step] at hStop
    exact absurd hStop (by simp)

/-- A machine that never halts has an empty halt-time domain. -/
theorem loop_haltTime_not_dom (a b : Nat) : ¬ (loop.haltTime a b).Dom := by
  intro hdom
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 hdom
  exact loop_not_firstHalt a b n ((loop.mem_haltTime_iff a b n).1 hn)

#guard loop.haltWithin 0 0 100 = none
#guard loop.run 0 0 7 = some ⟨0, 7, 0⟩

/-! ## A three-counter machine -/

/-- Counter contents of a three-counter machine. -/
def contents (x y z : Nat) : Fin 3 → Nat
  | 0 => x
  | 1 => y
  | 2 => z

/-- Drain counters `1` and `2` into counter `0`. -/
def sum3 : Machine (Fin 5) 3 where
  start := 0
  transition := fun
    | 0 => .decOrJump 1 1 2
    | 1 => .inc 0 0
    | 2 => .decOrJump 2 3 4
    | 3 => .inc 0 2
    | 4 => .halt

-- Six steps drain counter 1, a zero branch moves on, eight drain counter 2, a zero
-- branch reaches the halt state, and the halt is the seventeenth step.
#guard sum3.haltWithin (contents 2 3 4) 50 = some 17
#guard sum3.haltWithin (contents 2 3 4) 16 = none
#guard sum3.evalWithin 17 0 (contents 2 3 4) = some 9
#guard sum3.evalWithin 16 0 (contents 2 3 4) = none
#guard sum3.evalWithin 17 1 (contents 2 3 4) = some 0
#guard sum3.evalWithin 17 2 (contents 2 3 4) = some 0
#guard sum3.haltWithin (contents 0 0 0) 10 = some 3

/-- Running the machine proves the relational specification: with `2, 3, 4` in the
counters it halts with their sum in counter `0`. -/
example : sum3.Computes 0 (contents 2 3 4) 9 :=
  sum3.computes_of_evalWithin (fuel := 17) (by decide)

/-- The same machine as finite data: five control states over three counters. -/
def sum3Program : Program 3 := ⟨4, sum3⟩

-- `Program.rows` materializes the whole finite control in state order.
#guard sum3Program.rows.toList
  = [.decOrJump 1 1 2, .inc 0 0, .decOrJump 2 3 4, .inc 0 2, .halt]
#guard sum3Program.rows[2] = .decOrJump 2 3 4
#guard sum3Program.machine.haltWithin (contents 2 3 4) 50 = some 17

end Silmaril.Computability.CounterMachine.Examples
