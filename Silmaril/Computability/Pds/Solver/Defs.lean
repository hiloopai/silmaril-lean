module

public import Silmaril.Computability.Pds.Obligation.Thms

/-!
# The fast solver: optimized rounds, an early stop, and a tabulated acceptance check

[The saturation solver](../Saturation/Defs.lean) is the **specification**: its round
`Saturation.satStep` enumerates obligation sets with `Saturation.leadSets`, which
materializes a recursive Cartesian product, and its acceptance check
`Saturation.acceptsCheck` recurses into every obligation of every matching edge, so one
query unfolds a branching tree over the stack. Both are kept, and everything proved here is
proved **against them**.

This module is the executable solver that replaces both:

* `saturateDp` iterates the optimized round `Obligation.satStepDp`, whose candidate edges
  come from [the obligation-set dynamic program](../Obligation/Defs.lean);
* `saturateFix` is the same loop with an **early stop**: it stops as soon as a round adds no
  edge, so it does not run a fixed, astronomically large number of rounds. `fixFuel` is a
  fuel that always suffices (`Thms.satStableDp_saturateFix_fixFuel`), because every round
  that does not stop grows a nodup edge list inside the finite candidate universe;
* `acceptsCheckDp` evaluates acceptance by **one Boolean per state per stack suffix**, right
  to left, instead of recursing into the obligations. Each layer is computed once for all
  states, so no branching tree over the stack is enumerated.

The transfer theorems in `Thms` are all **up to edge membership** — `∀ e, e ∈ … ↔ e ∈ …` —
which is the equality the whole development is phrased with (`Saturation.SatClosed` asks for
its edge only up to the membership of its obligation set). List order is not claimed, and
is not preserved: the optimized round builds its candidates in a different order.

**No complexity claim.** Nothing here is an encoding or a charged machine semantics; see
[docs/projects/computability/pds-fast-solver.md](../../../../docs/projects/computability/pds-fast-solver.md) for what a
runtime statement would still need.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Solver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## Acceptance by one Boolean per state per suffix

`Saturation.acceptsCheck A q (γ :: β)` recurses into every obligation of every matching
edge, each on the same suffix `β`, so a query enumerates a tree whose branching is the
obligation sets'. The dynamic program below computes, for each suffix of the stack from the
right, **one Boolean per state of the ambient state list**, and each layer reads only the
previous layer. -/

section Accept

variable [DecidableEq S] [DecidableEq Γ]

/-- One Boolean per state: whether that state accepts the suffix the table is for. -/
abbrev BoolTable (S : Type u) := List (S × Bool)

/-- The Boolean of a state, or `false` when the state is absent from the table. A state
outside the ambient list is never asked about under the covering invariant. -/
def boolLookup : BoolTable S → S → Bool
  | [], _ => false
  | (p, b) :: rest, q => if p = q then b else boolLookup rest q

/-- The table for the empty suffix: a state accepts it exactly when it is final. -/
def acceptBase (states : List S) (A : Automaton S Γ) : BoolTable S :=
  states.map fun q => (q, A.final.contains q)

/-- One layer: the table for `γ :: β` read off the table for `β`. Every obligation is a
**lookup** in the previous layer, so the layer costs one scan of the matching edges per
state and nothing is recomputed. -/
def acceptLayer (states : List S) (A : Automaton S Γ) (tab : BoolTable S) (γ : Γ) :
    BoolTable S :=
  states.map fun q =>
    (q, (edgesFrom A q γ).any fun e => e.targets.all fun t => boolLookup tab t)

/-- The acceptance tables of every suffix of a word, right to left, each computed once. -/
def acceptTable (states : List S) (A : Automaton S Γ) : List Γ → BoolTable S
  | [] => acceptBase states A
  | γ :: w => acceptLayer states A (acceptTable states A w) γ

/-- **The tabulated acceptance check.** `Thms.acceptsCheckDp_eq_true_iff` proves it decides
`Automaton.Accepts` under the covering invariant, and
`Thms.acceptsCheckDp_eq_acceptsCheck` that it agrees with the specification check. -/
def acceptsCheckDp (states : List S) (A : Automaton S Γ) (q : S) (w : List Γ) : Bool :=
  boolLookup (acceptTable states A w) q

end Accept

/-! ## The optimized rounds -/

section Rounds

variable {P X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- `n` rounds of the optimized saturation step. The specification is
`Saturation.saturate`, which this agrees with up to edge membership
(`Thms.mem_saturateDp_iff`). -/
def saturateDp (states : List (P ⊕ X)) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    Nat → Automaton (P ⊕ X) Γ
  | 0 => A
  | n + 1 => satStepDp states s (saturateDp states s A n)

/-- Whether every edge of the first automaton is already an edge of the second. -/
def EdgesCovered (A' A : Automaton (P ⊕ X) Γ) : Bool :=
  (A'.edges).all fun e => A.edges.contains e

/-- Whether one optimized round adds nothing: the decidable stability check the early-stop
loop uses, and the one the correctness theorems take in place of a round bound. -/
def satStableDp (states : List (P ⊕ X)) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) : Bool :=
  EdgesCovered (satStepDp states s A) A

/-- **The early-stop loop.** One optimized round per step, stopping as soon as a round adds
no edge. The round is computed once per step and reused by the stability test. -/
def saturateFix (states : List (P ⊕ X)) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    Nat → Automaton (P ⊕ X) Γ
  | 0 => A
  | n + 1 =>
      let A' := satStepDp states s A
      if EdgesCovered A' A then A else saturateFix states s A' n

/-- A fuel the early-stop loop never exhausts: one more than the candidate count, since
every step that does not stop adds an edge to a deduplicated list of candidates.
`Thms.satStableDp_saturateFix_fixFuel` proves the loop is stable at this fuel, so the
correctness statement at it needs no stability witness. -/
abbrev fixFuel (states : List (P ⊕ X)) (letters : List Γ) : Nat :=
  states.length * (letters.length * 2 ^ states.length) + 1

end Rounds

end Silmaril.Computability.Pds.Solver
