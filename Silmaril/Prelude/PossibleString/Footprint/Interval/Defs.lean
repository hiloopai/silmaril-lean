module

public import Silmaril.Prelude.PossibleString.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Interval.Defs

/-!
# Footprints of half-open intervals

The adapter from `PossibleString.Interval` to `Footprint`. `ofInterval i` has the
points of `i`, so empty and reversed intervals give `⊥`. Membership of `ofInterval i`
is decided from the endpoints, without enumerating the interval.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Interval.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

/-- The footprint with the points of a half-open interval. -/
def ofInterval (i : Interval) : Footprint := ⟨i.toSet⟩

instance (i : Interval) (x : Nat) : Decidable (x ∈ ofInterval i) :=
  inferInstanceAs (Decidable (x ∈ i))

end Silmaril.PossibleString.Footprint
