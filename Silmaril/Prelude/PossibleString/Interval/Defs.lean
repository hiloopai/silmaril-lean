module

public import Mathlib.Order.Interval.Finset.Nat
public import Silmaril.Prelude.Span.Defs

/-!
# Half-open natural intervals

An `Interval` is a pair of natural endpoints `lo` and `hi` denoting the points `[lo, hi)`.
The endpoints are data, not a point set: `⟨3, 3⟩` and `⟨7, 7⟩` are distinct empty intervals,
and a *reversed* interval (`hi < lo`) is allowed and also has no points.

* membership `x ∈ i` is decided from the endpoints; `toSet` is the point set without
  enumerating it, and `toFinset` enumerates the `length` points;
* `Contains`, `Adjacent` and `Separated` are relations on endpoints. They agree with the
  point-set reading only for nonempty intervals (see each docstring);
* `splitAt` cuts an interval at a boundary;
* `ofAbsolute` and `toAbsolute?` translate to and from `Silmaril.Span.Absolute`.

Theorems are in `Silmaril.Prelude.PossibleString.Interval.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString

/-- The half-open natural interval `[lo, hi)`. Reversed endpoints (`hi < lo`) are allowed and
denote no points. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Interval

/-- `x ∈ i` when `i.lo ≤ x` and `x < i.hi`. -/
instance : Membership Nat Interval := ⟨fun i x => i.lo ≤ x ∧ x < i.hi⟩

instance (x : Nat) (i : Interval) : Decidable (x ∈ i) :=
  inferInstanceAs (Decidable (i.lo ≤ x ∧ x < i.hi))

/-- The interval has at least one point. -/
def Nonempty (i : Interval) : Prop := i.lo < i.hi

instance (i : Interval) : Decidable i.Nonempty := inferInstanceAs (Decidable (i.lo < i.hi))

/-- The number of points, `hi - lo`; zero for empty and reversed intervals. -/
def length (i : Interval) : Nat := i.hi - i.lo

/-- The points of the interval as a set. Nothing is enumerated. -/
def toSet (i : Interval) : Set Nat := {x | x ∈ i}

/-- The points of the interval as a finite set. This enumerates `length` points; use `x ∈ i`
or `toSet` when only membership is needed. -/
def toFinset (i : Interval) : Finset Nat := Finset.Ico i.lo i.hi

/-- Structural containment of endpoints: `outer.lo ≤ inner.lo` and `inner.hi ≤ outer.hi`.

This is stronger than inclusion of points when `inner` is empty or reversed: `⟨0, 3⟩` does not
contain `⟨5, 5⟩`, although `⟨5, 5⟩` has no points. For nonempty `inner` the two readings agree
(`contains_iff_toSet_subset`). -/
def Contains (outer inner : Interval) : Prop := outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

instance (outer inner : Interval) : Decidable (outer.Contains inner) :=
  inferInstanceAs (Decidable (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi))

/-- Cut at `cut`: the pieces are `[lo, cut)` and `[cut, hi)`. They cover `i` when
`lo ≤ cut ≤ hi` (`splitAt_fst_union_snd`). -/
def splitAt (i : Interval) (cut : Nat) : Interval × Interval :=
  (⟨i.lo, cut⟩, ⟨cut, i.hi⟩)

/-- One interval ends exactly where the other starts, in either order. Adjacent intervals are
disjoint, and two adjacent ordered intervals cover exactly the joined interval
(`adjacent_union`). -/
def Adjacent (left right : Interval) : Prop := left.hi = right.lo ∨ right.hi = left.lo

instance (left right : Interval) : Decidable (left.Adjacent right) :=
  inferInstanceAs (Decidable (left.hi = right.lo ∨ right.hi = left.lo))

/-- One interval ends strictly before the other starts, in either order, leaving at least one
point between them. -/
def Separated (left right : Interval) : Prop := left.hi < right.lo ∨ right.hi < left.lo

instance (left right : Interval) : Decidable (left.Separated right) :=
  inferInstanceAs (Decidable (left.hi < right.lo ∨ right.hi < left.lo))

/-- The interval with the same points as an absolute span: `[start, start + length)`. -/
def ofAbsolute (span : Span.Absolute) : Interval := ⟨span.start, span.stop⟩

/-- The absolute span with the same endpoints, or `none` for a reversed interval. -/
def toAbsolute? (i : Interval) : Option Span.Absolute := Span.Absolute.ofBounds i.lo i.hi

end Interval

end Silmaril.PossibleString
