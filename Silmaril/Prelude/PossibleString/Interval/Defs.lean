module

public import Mathlib.Data.Finset.Interval
public import Silmaril.Prelude.Span.Defs

/-! Generic half-open natural interval geometry.

An interval denotes `[lo, hi)`. The endpoint representation permits empty and reversed
intervals so callers can preserve structural bounds. `toSet` is the nonenumerating set view.
-/

@[expose] public section
namespace Silmaril.PossibleString

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Interval

instance : Membership Nat Interval := ⟨fun i x => i.lo ≤ x ∧ x < i.hi⟩
instance (x : Nat) (i : Interval) : Decidable (x ∈ i) :=
  inferInstanceAs (Decidable (i.lo ≤ x ∧ x < i.hi))

def Nonempty (i : Interval) : Prop := i.lo < i.hi
instance (i : Interval) : Decidable i.Nonempty := inferInstanceAs (Decidable (i.lo < i.hi))

def toSet (i : Interval) : Set Nat := {x | x ∈ i}
def toFinset (i : Interval) : Finset Nat :=
  (Finset.range (i.hi - i.lo)).image (· + i.lo)

def Contains (outer inner : Interval) : Prop :=
  outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

def splitAt (i : Interval) (cut : Nat) : Interval × Interval :=
  (⟨i.lo, cut⟩, ⟨cut, i.hi⟩)

def Adjacent (left right : Interval) : Prop :=
  left.hi = right.lo ∨ right.hi = left.lo

def Separated (left right : Interval) : Prop :=
  left.hi < right.lo ∨ right.hi < left.lo

/-- Convert a forward interval to the existing absolute span representation.
Reversed intervals have no span representation and return `none`. -/
def toAbsolute? (i : Interval) : Option Silmaril.Span.Absolute :=
  if _h : i.lo ≤ i.hi then some ⟨i.lo, i.hi - i.lo⟩ else none

end Interval

end Silmaril.PossibleString
