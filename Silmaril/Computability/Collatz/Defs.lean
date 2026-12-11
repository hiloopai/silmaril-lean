module

public import Init.Data.List.Range

/-!
A per-input Collatz loop, its sequential beep observations, and a fair cycle search.
Each odd step is `3*n+1` and each even step is `n/2`. A certificate excludes
the orbit through 1. See `docs/projects/computability/collatz-cycle-search.md` for the scope,
step conventions and future machine compilation contract.
-/

@[expose] public section

namespace Silmaril.Computability.Collatz

/-- One ordinary Collatz update. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Advance by exactly this many ordinary updates. Zero updates leave the input in place. -/
def iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterate k (step n)

/-- Test whether the per-input loop stops at 1 within the given number of ordinary updates.
The initial value is tested even with zero updates available. -/
def haltsWithin : Nat → Nat → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || haltsWithin k (step n)

/-- The per-input loop has a finite execution stopping at 1. -/
def OrbitHalts (n : Nat) : Prop :=
  ∃ fuel, haltsWithin fuel n = true

/-- Every positive input eventually reaches 1 under ordinary Collatz iteration. -/
def Conjecture : Prop :=
  ∀ n, 0 < n → ∃ k, iterate k n = 1

/-- A sequential loop starting from input 1 emits one beep per completed input.
An additional beep requires that the next input's per-input loop halts. -/
inductive EmitsAtLeast : Nat → Prop
  | zero : EmitsAtLeast 0
  | next {k : Nat} : EmitsAtLeast k → OrbitHalts (k + 1) → EmitsAtLeast (k + 1)

/-- The shortcut that combines an odd update with the following division by two. -/
def acceleratedStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Advance by the given number of updates, rejecting 1 at any position before the endpoint. -/
def iterateUnlessOne : Nat → Nat → Option Nat
  | 0, n => some n
  | k + 1, n => if n = 1 then none else iterateUnlessOne k (step n)

/-- A proposed cycle specified by its start and a return time in ordinary updates. -/
structure CycleWitness where
  start : Nat
  period : Nat
  deriving DecidableEq, Repr

/-- A positive orbit returns to its start after a positive period and avoids 1 on that lap. -/
def IsNontrivialCycle (w : CycleWitness) : Prop :=
  0 < w.start ∧ 0 < w.period ∧ iterate w.period w.start = w.start ∧
    ∀ i < w.period, iterate i w.start ≠ 1

/-- A positive integer whose orbit never reaches 1. -/
def IsCounterexample (n : Nat) : Prop :=
  0 < n ∧ ∀ k, iterate k n ≠ 1

/-- Check a proposed cycle in a single pass over its ordinary updates. -/
def checkCycle (w : CycleWitness) : Bool :=
  decide (0 < w.start) && decide (0 < w.period) &&
    (iterateUnlessOne w.period w.start == some w.start)

/-- The positive pairs with sum `d + 2`, in ascending start order. -/
def diagonal (d : Nat) : List CycleWitness :=
  (List.range (d + 1)).map fun i => ⟨i + 1, d + 1 - i⟩

/-- Return the first accepted pair on diagonal `d`, if any. -/
def searchStage (d : Nat) : Option CycleWitness :=
  (diagonal d).find? checkCycle

/-- Search the first `stages` diagonals, beginning with diagonal zero. -/
def searchWithin (stages : Nat) : Option CycleWitness :=
  (List.range stages).findSome? searchStage

/-- The unbounded search returns `w` if a finite prefix returns it. -/
def Returns (w : CycleWitness) : Prop :=
  ∃ stages, searchWithin stages = some w

end Silmaril.Computability.Collatz
