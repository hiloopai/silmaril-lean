module

public import Silmaril.Computability.Pds.Obligation.Thms

/-!
# A computed regression for the obligation-set dynamic program

A three-state automaton whose edges out of one state exercise the three cases the dynamic
program is for:

* a **duplicate** target list (`[b, b]`) — the old enumeration unions the same set with
  itself and keeps the duplicated-element list, the fold canonicalizes it away;
* **overlapping** choices — two different edges whose obligation sets coincide, which the
  old enumeration lists twice and the fold deduplicates;
* an **empty obligation set** — an edge with no targets, whose fold is the empty union.

Every claim below is a computation. The contrast with `Saturation.leadSets` is checked
explicitly, so the duplication the dynamic program removes is visible rather than asserted.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Obligation.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation

/-- The one letter of the alphabet. -/
inductive Letter where
  /-- The only letter. -/
  | x
  deriving DecidableEq, Repr

/-- Three automaton states. -/
inductive St where
  /-- The state the edges leave. -/
  | a
  /-- A target. -/
  | b
  /-- Another target. -/
  | c
  deriving DecidableEq, Repr

/-- The state list the obligation sets are canonicalized against. -/
def states : List St := [.a, .b, .c]

/-- `a --x--> {b}`, `a --x--> {b, b}` (a duplicate target) and `a --x--> {b, c}`
(overlapping with the first), with `b` and `c` leading to the empty obligation set. -/
def A : Automaton St Letter :=
  { edges :=
      [⟨.a, .x, [.b]⟩, ⟨.a, .x, [.b, .b]⟩, ⟨.a, .x, [.b, .c]⟩,
        ⟨.b, .x, []⟩, ⟨.c, .x, []⟩]
    final := [.b, .c] }

/-- Every edge's obligations lie in the state list: the invariant
`mem_leadSetsDp_iff` needs. -/
theorem hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states := by decide

/-! ## Duplicates and overlaps

The three edges out of `a` give only **two** distinct canonical obligation sets, because the
duplicate target collapses and two edges coincide. -/

example : (leadSetsDp states A St.a [Letter.x]).length = 2 := by decide

example : [St.b] ∈ leadSetsDp states A St.a [Letter.x] := by decide

example : [St.b, St.c] ∈ leadSetsDp states A St.a [Letter.x] := by decide

/-- The old enumeration lists **three**, one per edge, and keeps the duplicated-element
list. -/
example : (leadSets A St.a [Letter.x]).length = 3 := by decide

example : [St.b, St.b] ∈ leadSets A St.a [Letter.x] := by decide

/-- …which is not canonical: the dynamic program's entries all are. -/
example : [St.b, St.b] ∉ leadSetsDp states A St.a [Letter.x] := by decide

example : ∀ T ∈ leadSetsDp states A St.a [Letter.x], T = canon states T := by decide

/-! ## Empty obligation sets

An edge with no targets folds to the empty union, and that is the only obligation set its
source leads to. -/

example : leadSetsDp states A St.b [Letter.x] = [[]] := by decide

example : leadSetsDp states A St.c [Letter.x] = [[]] := by decide

/-! ## The duplication compounds, and the dynamic program does not

At length two every edge out of `a` leads to the same obligation set — the empty one — so
the dynamic program has one entry while the old enumeration still lists one per edge. -/

example : (leadSetsDp states A St.a [Letter.x, Letter.x]).length = 1 := by decide

example : leadSetsDp states A St.a [Letter.x, Letter.x] = [[]] := by decide

example : (leadSets A St.a [Letter.x, Letter.x]).length = 3 := by decide

/-- The entries stay inside the cardinality bound, here `2 ^ 3 = 8`. -/
example : (leadSetsDp states A St.a [Letter.x]).length ≤ 2 ^ states.length := by decide

/-! ## The optimized saturation round agrees with the original

A one-rule system whose rule has a **duplicate** target. The optimized round folds the two
targets incrementally; the original takes a `List.sections` product over them. They propose
the same edges. -/

/-- Two control locations. -/
inductive Loc where
  /-- The rule's source. -/
  | p0
  /-- The rule's target. -/
  | p1
  deriving DecidableEq, Repr

/-- The solver's states for the small system. -/
def sstates : List (Loc ⊕ Unit) := [Sum.inl .p0, Sum.inl .p1, Sum.inr ()]

/-- `⟨p0, x⟩ ↪ {⟨p1, ε⟩, ⟨p1, ε⟩}`: the same target twice. -/
def sys : System Loc Letter := ⟨[⟨.p0, .x, [⟨.p1, []⟩, ⟨.p1, []⟩]⟩]⟩

/-- An edgeless target automaton. -/
def A₀ : Automaton (Loc ⊕ Unit) Letter := { edges := [], final := [Sum.inl .p1] }

example : ∀ e ∈ satCandidatesDp sstates sys A₀, e ∈ satCandidates sstates sys A₀ := by
  decide

example : ∀ e ∈ satCandidates sstates sys A₀, e ∈ satCandidatesDp sstates sys A₀ := by
  decide

/-- Both propose the one edge the saturation rule calls for. -/
example : satCandidatesDp sstates sys A₀ = [⟨Sum.inl .p0, .x, [Sum.inl .p1]⟩] := by decide

end Silmaril.Computability.Pds.Obligation.Examples
