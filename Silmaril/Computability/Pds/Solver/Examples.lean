module

public import Silmaril.Computability.Pds.Solver.Thms

/-!
# The fast solver, run

Small computed checks of the two replacements, each against the specification it stands in
for.

* the tabulated acceptance check against `Saturation.acceptsCheck`, including a vacuous
  obligation set and a state outside the ambient list;
* the early-stop loop against `Saturation.saturate`, including the stop itself.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Solver.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Solver

/-- The one letter of the stack alphabet. -/
inductive Letter where
  /-- The only letter. -/
  | x
  deriving DecidableEq, Repr

/-! ## Acceptance, tabulated -/

/-- Three automaton states. -/
inductive St where
  /-- Accepts two letters. -/
  | a
  /-- Accepts one letter. -/
  | b
  /-- Final, and vacuous on anything nonempty. -/
  | c
  deriving DecidableEq, Repr

/-- The ambient state list. -/
def states : List St := [.a, .b, .c]

/-- `a --x--> {b}`, `b --x--> {c}` and `c --x--> ∅`, with `c` final. -/
def A : Automaton St Letter :=
  { edges := [⟨.a, .x, [.b]⟩, ⟨.b, .x, [.c]⟩, ⟨.c, .x, []⟩]
    final := [.c] }

theorem hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states := by decide

/-- Two letters from `a` reach the final state. -/
example : acceptsCheckDp states A St.a [Letter.x, Letter.x] = true := by decide

/-- One does not: `b` is not final. -/
example : acceptsCheckDp states A St.a [Letter.x] = false := by decide

/-- **The vacuous obligation set accepts outright**: the edge out of `c` has no
obligations. -/
example : acceptsCheckDp states A St.c [Letter.x] = true := by decide

example : acceptsCheckDp states A St.c [] = true := by decide

/-- **The tabulated check and the specification check agree**, on every state and every
word up to length three. -/
example : ∀ q ∈ states, ∀ w ∈ [[], [Letter.x], [Letter.x, Letter.x],
    [Letter.x, Letter.x, Letter.x]], acceptsCheckDp states A q w = acceptsCheck A q w := by
  decide

/-- **The covering invariant is not decoration.** Asked about a state outside the ambient
list, the table has no entry and the check is `false` even though the state does accept the
word — which is why `acceptsCheckDp_eq_true_iff` asks for `q ∈ states`. -/
example : acceptsCheckDp [St.a] A St.c [] = false := by decide

example : acceptsCheck A St.c [] = true := by decide

/-! ## The early-stop loop -/

/-- Two control locations. -/
inductive Loc where
  /-- Pushes a letter and moves on. -/
  | p0
  /-- Pops with no obligation. -/
  | p1
  deriving DecidableEq, Repr

/-- The solver's states: the two locations as roots, and one auxiliary state. -/
def sstates : List (Loc ⊕ Unit) := [Sum.inl .p0, Sum.inl .p1, Sum.inr ()]

/-- `⟨p0, x⟩ ↪ {⟨p1, x⟩}` and `⟨p1, x⟩ ↪ ∅`: the second rule is the vacuous one. -/
def sys : System Loc Letter :=
  ⟨[⟨.p0, .x, [⟨.p1, [.x]⟩]⟩, ⟨.p1, .x, []⟩]⟩

/-- An edgeless target automaton accepting the empty stack at `p1`. -/
def A₀ : Automaton (Loc ⊕ Unit) Letter := { edges := [], final := [Sum.inl .p1] }

/-- The first round adds something, so the loop does not stop at once. -/
example : satStableDp sstates sys A₀ = false := by decide

/-- **The loop stops**, and its own test says so. -/
example : satStableDp sstates sys (saturateFix sstates sys A₀ 5) = true := by decide

/-- It stopped before the fuel ran out: more fuel changes nothing. -/
example : (saturateFix sstates sys A₀ 5).edges = (saturateFix sstates sys A₀ 2).edges := by
  decide

/-- **The optimized rounds and the specification rounds have the same edges**, in both
directions, at a round where both have stabilized. -/
example : ∀ e ∈ (saturateDp sstates sys A₀ 3).edges, e ∈ (saturate sstates sys A₀ 3).edges := by
  decide

example : ∀ e ∈ (saturate sstates sys A₀ 3).edges, e ∈ (saturateDp sstates sys A₀ 3).edges := by
  decide

/-- The loop's output has the same edges as a specification round too — the concrete
witness of `exists_mem_saturateFix_iff` here. -/
example : ∀ e ∈ (saturateFix sstates sys A₀ 5).edges, e ∈ (saturate sstates sys A₀ 3).edges := by
  decide

example : ∀ e ∈ (saturate sstates sys A₀ 3).edges, e ∈ (saturateFix sstates sys A₀ 5).edges := by
  decide

/-- The final states are untouched by either solver. -/
example : (saturateFix sstates sys A₀ 5).final = A₀.final := by decide

end Silmaril.Computability.Pds.Solver.Examples
