module

public import Silmaril.Computability.CounterMachine.Two.Macros.Thms
public meta import Silmaril.Computability.CounterMachine.Two.Defs
public meta import Silmaril.Computability.CounterMachine.Two.Macros.Defs

/-!
# Running the two-counter arithmetic macros

The contracts of `Thms` are equations at exact instruction counts, so they can be
checked by running the machines: each `#guard` below compares a real run against the
cost formula and the configuration the contract predicts.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine.Two.Macros.Examples

/-! ## Multiplication by three -/

-- The drain phase alone: 4 units of `a` become 12 units of `b` in `drainCost 3 4 = 17`
-- instructions.
#guard (mulMachine 2).runFrom (drainCost 3 4) ⟨.drain, 4, 0⟩ == some ⟨.move, 0, 12⟩
#guard drainCost 3 4 == 17

-- Both phases: `(4, 0) ↦ (12, 0)` in `mulCost 3 4 0 = 42` instructions, and the halt
-- is the next one.
#guard mulCost 3 4 0 == 42
#guard (mulMachine 2).run 4 0 (mulCost 3 4 0) == some ⟨.done, 12, 0⟩
#guard (mulMachine 2).haltWithin 4 0 100 == some 43
#guard (mulMachine 2).haltWithin 4 0 42 == none

-- The cost formula is exact on a range of inputs, and so is the product.
#guard [0, 1, 2, 3, 5, 9].all fun a =>
  (mulMachine 2).haltWithin a 0 2000 == some (mulCost 3 a 0 + 1)
#guard [0, 1, 2, 3, 5, 9].all fun a =>
  (mulMachine 2).run a 0 (mulCost 3 a 0) == some ⟨.done, 3 * a, 0⟩

-- Multiplication by one and by five, from the same construction.
#guard [0, 1, 4, 7].all fun a =>
  (mulMachine 0).run a 0 (mulCost 1 a 0) == some ⟨.done, a, 0⟩
#guard [0, 1, 4, 7].all fun a =>
  (mulMachine 4).run a 0 (mulCost 5 a 0) == some ⟨.done, 5 * a, 0⟩

-- Multiply-accumulate: a nonempty scratch counter is added to the product.
#guard (mulMachine 2).runFrom (mulCost 3 4 6) ⟨.drain, 4, 6⟩ == some ⟨.done, 18, 0⟩

/-- The proved contract, specialized and evaluated. -/
example : (mulMachine 2).runFrom (mulCost 3 4 0) ⟨.drain, 4, 0⟩ = some ⟨.done, 12, 0⟩ := by
  simpa using mulMachine_runs 2 4

/-! ## Division by three with remainder -/

-- `14 = 4 * 3 + 2`: the quotient lands in counter `b` and the halting state names the
-- remainder, in `divModCost 3 14 = 19` instructions.
#guard divModCost 3 14 == 19
#guard (divModMachine 2).run 14 0 (divModCost 3 14) == some ⟨.stop 2, 0, 4⟩
#guard (divModMachine 2).haltWithin 14 0 100 == some 20
#guard (divModMachine 2).haltWithin 14 0 19 == none

-- Exact cost and exact quotient-remainder split on a range of inputs.
#guard [0, 1, 2, 3, 4, 9, 14, 20].all fun a =>
  (divModMachine 2).haltWithin a 0 2000 == some (divModCost 3 a + 1)
#guard [0, 1, 2, 3, 4, 9, 14, 20].all fun a =>
  (divModMachine 2).run a 0 (divModCost 3 a) == some ⟨.stop (index 2 (a % 3)), 0, a / 3⟩

-- Division by one leaves no remainder, and division by five keeps four of them apart.
#guard [0, 3, 7].all fun a =>
  (divModMachine 0).run a 0 (divModCost 1 a) == some ⟨.stop 0, 0, a⟩
#guard [0, 1, 4, 5, 13].all fun a =>
  (divModMachine 4).run a 0 (divModCost 5 a) == some ⟨.stop (index 4 (a % 5)), 0, a / 5⟩

-- The quotient is added to whatever counter `b` already held.
#guard (divModMachine 2).runFrom (divModCost 3 14) ⟨.test 0, 14, 10⟩
  == some ⟨.stop 2, 0, 14⟩

/-- The proved contract, specialized and evaluated. -/
example : (divModMachine 2).runFrom (divModCost 3 14) ⟨.test 0, 14, 0⟩
    = some ⟨.stop 2, 0, 4⟩ := by
  have hentry : index 2 0 = 0 := by decide
  have hstop : index 2 2 = 2 := by decide
  simpa [hentry, hstop] using divModMachine_runs 2 14 0

/-! ## The counter swap

The swapped machine runs the mirrored macro: the first phase of `mulMachine 2` drains
counter `b` into counter `a` instead. -/

#guard (swapMachine (mulMachine 2)).runFrom (drainCost 3 4) ⟨.drain, 0, 4⟩
  == some ⟨.move, 12, 0⟩

/-- The mirror is the swap of the proved drain contract, not a second development. -/
example : (swapMachine (mulMachine 2)).runFrom (drainCost 3 4) ⟨.drain, 0, 4⟩
    = some ⟨.move, 12, 0⟩ := by
  have h := runFrom_swap (mulMachine_drain_runs 2 4 0)
  simpa using h

/-! ## Branching on divisibility -/

-- `12 = 4 * 3`: the branch divides and keeps the quotient, in
-- `divisibleCost 3 12 = 26` instructions.
#guard divisibleCost 3 12 == 26
#guard (branchMachine 2).run 12 0 (divisibleCost 3 12) == some ⟨.divisible, 4, 0⟩
#guard (branchMachine 2).haltWithin 12 0 500 == some 27

-- `14` is not divisible by three, so the branch puts the counter back, in
-- `indivisibleCost 3 14 = 38` instructions.
#guard indivisibleCost 3 14 == 38
#guard (branchMachine 2).run 14 0 (indivisibleCost 3 14) == some ⟨.indivisible, 14, 0⟩
#guard (branchMachine 2).haltWithin 14 0 500 == some 39

-- Both branches, with their costs, over a range of counters and two divisors.
#guard [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 20].all fun a =>
  if a % 3 == 0 then
    (branchMachine 2).run a 0 (divisibleCost 3 a) == some ⟨.divisible, a / 3, 0⟩
  else
    (branchMachine 2).run a 0 (indivisibleCost 3 a) == some ⟨.indivisible, a, 0⟩
#guard [0, 1, 2, 3, 8, 9, 15].all fun a =>
  if a % 2 == 0 then
    (branchMachine 1).run a 0 (divisibleCost 2 a) == some ⟨.divisible, a / 2, 0⟩
  else
    (branchMachine 1).run a 0 (indivisibleCost 2 a) == some ⟨.indivisible, a, 0⟩

/-- The proved positive branch, specialized and evaluated. -/
example : (branchMachine 2).runFrom (divisibleCost 3 12) ⟨.test (index 2 0), 12, 0⟩
    = some ⟨.divisible, 4, 0⟩ := by
  simpa using branchMachine_positive 2 12 (by decide)

/-- The proved negative branch, specialized and evaluated. -/
example : (branchMachine 2).runFrom (indivisibleCost 3 14) ⟨.test (index 2 0), 14, 0⟩
    = some ⟨.indivisible, 14, 0⟩ := by
  simpa using branchMachine_negative 2 14 (by decide)

/-! ## What the branch is for

Read a single counter as `2 ^ x * 3 ^ y`, the Gödel encoding of two counters. Then
multiplying by a prime increments that counter's exponent, dividing by it decrements,
and failing to divide reports the exponent zero while leaving the encoded pair intact.
These runs are that reading, on the encoded pairs `(2, 1)`, `(1, 1)` and `(0, 2)`;
nothing here composes them into a simulation of a `k`-counter machine. -/

-- `12 = 2 ^ 2 * 3 ^ 1`. Dividing by two decrements `x`, leaving `6 = 2 ^ 1 * 3 ^ 1`.
#guard (branchMachine 1).run 12 0 (divisibleCost 2 12) == some ⟨.divisible, 6, 0⟩
-- Dividing the same counter by three decrements `y`, leaving `4 = 2 ^ 2 * 3 ^ 0`.
#guard (branchMachine 2).run 12 0 (divisibleCost 3 12) == some ⟨.divisible, 4, 0⟩
-- Multiplying by two increments `x` again: `6 ↦ 12`.
#guard (mulMachine 1).run 6 0 (mulCost 2 6 0) == some ⟨.done, 12, 0⟩
-- `9 = 2 ^ 0 * 3 ^ 2` has `x = 0`: the branch reports it and restores the counter.
#guard (branchMachine 1).run 9 0 (indivisibleCost 2 9) == some ⟨.indivisible, 9, 0⟩

end Silmaril.Computability.CounterMachine.Two.Macros.Examples
