module

public import Silmaril.Computability.Pds.Cost.Thms

/-!
# The charged evaluator, run

A two-rule system, decided on a two-symbol stack, with the charges **computed**. Every
number below is a kernel computation, so the model is not only proved about but exercised:
the charge is a number the evaluator produces, and its value is the fast solver's own
decision.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Cost.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost

/-- The one letter of the stack alphabet. -/
inductive Letter where
  /-- The only letter. -/
  | x
  deriving DecidableEq, Repr

/-- Two control locations. -/
inductive Loc where
  /-- Pushes a letter and moves on. -/
  | p0
  /-- Pops with no obligation. -/
  | p1
  deriving DecidableEq, Repr

/-- The solver's states. -/
def sstates : List (Loc ⊕ Unit) := [Sum.inl .p0, Sum.inl .p1, Sum.inr ()]

/-- `⟨p0, x⟩ ↪ {⟨p1, x⟩}` and `⟨p1, x⟩ ↪ ∅`. -/
def sys : System Loc Letter :=
  ⟨[⟨.p0, .x, [⟨.p1, [.x]⟩]⟩, ⟨.p1, .x, []⟩]⟩

/-- An edgeless target automaton accepting the empty stack at `p1`. -/
def A₀ : Automaton (Loc ⊕ Unit) Letter := { edges := [], final := [Sum.inl .p1] }

/-- The query: the stack `x x` at the location `p0`. -/
def stack : List Letter := [Letter.x, Letter.x]

/-! ## The charge is a computed number

With `cmp := 1` — the finite-index reading, one unit per atom comparison — the whole path
costs **475**. -/

example : (solveAndCheckC 1 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).cost = 475 := by decide

/-- **The value is the fast solver's decision**, here checked rather than only proved. -/
example : (solveAndCheckC 1 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).value
    = acceptsCheckDp sstates (saturateFix sstates sys A₀ 5) (Sum.inl Loc.p0) stack := by
  decide

example : (solveAndCheckC 1 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).value = true := by decide

/-! ## Where the charge goes

The loop and the final membership account for the whole path, and one round is a small part
of the loop. -/

example : (satStepDpC 1 sstates sys A₀).cost = 90 := by decide

example : (saturateFixC 1 sstates sys A₀ 5).cost = 401 := by decide

example : (acceptsCheckDpC 1 sstates (saturateFix sstates sys A₀ 5)
    (Sum.inl Loc.p0) stack).cost = 74 := by decide

example : 401 + 74 = 475 := by decide

/-! ## Linear in the comparison charge

`cmp` is a parameter and the charge is linear in it: 382 comparisons-free units plus 93
comparisons. -/

example : (solveAndCheckC 0 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).cost = 382 := by decide

example : (solveAndCheckC 3 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).cost = 661 := by decide

example : 661 - 382 = 3 * (475 - 382) := by decide

/-! ## The proved bound holds here, with enormous slack

The size parameter of this run is 13 and the budget 28, so the proved bound is `28 ^ 47 · 2`
— about `10 ^ 68`, against an actual charge of 475. The bound's exponent is **not
optimized**: what it states is that the charge is a fixed power of the budget, hence
polynomial in the size and single-exponential in the number of ambient states. -/

example : size sstates [Letter.x] sys A₀ stack = 13 := by decide

example : budget sstates [Letter.x] sys A₀ stack 5 = 28 := by decide

example : (solveAndCheckC 1 sstates sys A₀ 5 (Sum.inl Loc.p0) stack).cost
    ≤ budget sstates [Letter.x] sys A₀ stack 5 ^ 47 * (1 + 1) := by decide

end Silmaril.Computability.Pds.Cost.Examples
