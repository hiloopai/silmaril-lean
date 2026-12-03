module

public import Silmaril.Prelude.PossibleString.Interval.Defs
public import Mathlib.Data.Finset.Sort

/-!
# Maximal runs of a finite set of naturals

A run list is a `List Interval`. It is `Canonical` when every run is nonempty and each run ends
strictly before the next one starts, so at least one missing point separates consecutive runs.
Every finite set of naturals is covered by exactly one canonical run list: its maximal contiguous
runs in increasing order (`Silmaril.PossibleString.Runs.eq_ofFinset_iff`).

* `ofFinset s` computes those runs by sorting `s` and coalescing consecutive members
  (`ofSorted`). It sorts `s` and makes one linear pass, and never visits a point outside `s`,
  so a sparse set at high addresses is cheap.
* `add i runs` adds an interval to a run list and merges the runs it overlaps or touches.
  `normalize` folds `add` over any family of intervals. Neither enumerates points.

Theorems are in `Silmaril.Prelude.PossibleString.Runs.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Runs

/-- Some run contains `x`. -/
def Covers (runs : List Interval) (x : Nat) : Prop := ∃ r ∈ runs, x ∈ r

instance (runs : List Interval) (x : Nat) : Decidable (Covers runs x) :=
  inferInstanceAs (Decidable (∃ r ∈ runs, x ∈ r))

/-- The covered points as a set. Nothing is enumerated. -/
def toSet (runs : List Interval) : Set Nat := {x | Covers runs x}

/-- The covered points as a finite set. This enumerates every point of every run. -/
def toFinset : List Interval → Finset Nat
  | [] => ∅
  | r :: rs => r.toFinset ∪ toFinset rs

/-- Every run is nonempty, and each run ends strictly before the next one starts. -/
def Canonical : List Interval → Prop
  | [] => True
  | [r] => r.Nonempty
  | r :: s :: rs => r.Nonempty ∧ r.hi < s.lo ∧ Canonical (s :: rs)

instance instDecidableCanonical : (runs : List Interval) → Decidable (Canonical runs)
  | [] => isTrue trivial
  | [r] => inferInstanceAs (Decidable r.Nonempty)
  | r :: s :: rs =>
    have := instDecidableCanonical (s :: rs)
    inferInstanceAs (Decidable (r.Nonempty ∧ r.hi < s.lo ∧ Canonical (s :: rs)))

/-- Put the point `x` in front of runs of larger points. The first run is extended when it starts
at `x + 1`; otherwise `x` starts a new run. -/
def pushPoint (x : Nat) : List Interval → List Interval
  | [] => [⟨x, x + 1⟩]
  | r :: rs => if x + 1 = r.lo then ⟨x, r.hi⟩ :: rs else ⟨x, x + 1⟩ :: r :: rs

/-- The maximal runs of a strictly increasing list of points, in one pass. -/
def ofSorted (points : List Nat) : List Interval := points.foldr pushPoint []

/-- The maximal runs of a finite set, in increasing order. -/
def ofFinset (s : Finset Nat) : List Interval := ofSorted (s.sort (· ≤ ·))

/-- Add an interval to a run list. Runs that end strictly before `i` or start strictly after it
are kept. Runs that overlap or touch `i` are merged with it. An empty `i` changes nothing. -/
def add (i : Interval) : List Interval → List Interval
  | [] => if i.Nonempty then [i] else []
  | r :: rs =>
    if ¬ i.Nonempty then r :: rs
    else if i.hi < r.lo then i :: r :: rs
    else if r.hi < i.lo then r :: add i rs
    else add ⟨min i.lo r.lo, max i.hi r.hi⟩ rs

/-- The canonical run list covering the same points as a family of intervals. -/
def normalize (family : List Interval) : List Interval := family.foldr add []

end Silmaril.PossibleString.Runs
