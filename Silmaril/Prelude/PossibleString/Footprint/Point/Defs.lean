module

public import Silmaril.Prelude.PossibleString.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Basic

/-!
# Footprints of set-valued points

The adapter from `PossibleString.Point` to `Footprint`.

* `ofSupport p` is the *actual* support of `p`: the coordinates whose value set is
  nonempty. A declared range or a logical end does not enter it; a hole (an empty
  value set) inside a range is not in the support.
* `s.restrict p` keeps the cells of `p` inside the scope `s` and empties the others;
  `s.erase p` empties the cells inside `s` and keeps the others.
* `s.overwrite q p` takes every cell inside `s` from `q` and every other cell from
  `p`. Holes of `q` inside `s` are copied too, so they erase the cells of `p` there.
* `patch q p` takes the cells where `q` is nonempty from `q` and every other cell
  from `p`: a hole of `q` preserves `p`. It is `overwrite` over the support of `q`.
* `AgreeOn s p q`: the points have the same value set at every coordinate of `s`.

None of these decides membership: they are pointwise set constructions, not
executable reads.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Point.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

universe u

variable {α : Type u}

/-- The coordinates at which a point has a possible value. -/
def ofSupport (p : Point α) : Footprint := ⟨support p⟩

/-- Keep the cells inside the scope and empty the others. -/
def restrict (s : Footprint) (p : Point α) : Point α := fun i => {x | i ∈ s ∧ x ∈ p i}

/-- Empty the cells inside the scope and keep the others. -/
def erase (s : Footprint) (p : Point α) : Point α := fun i => {x | i ∉ s ∧ x ∈ p i}

/-- Take every cell inside the scope from `q`, holes included, and every other cell
from `p`. -/
def overwrite (s : Footprint) (q p : Point α) : Point α :=
  fun i => {x | (i ∈ s ∧ x ∈ q i) ∨ (i ∉ s ∧ x ∈ p i)}

/-- Take the cells where `q` is nonempty from `q` and every other cell from `p`. -/
def patch (q p : Point α) : Point α := (ofSupport q).overwrite q p

/-- Two points have the same value set at every coordinate of the scope. -/
def AgreeOn (s : Footprint) (p q : Point α) : Prop := ∀ i ∈ s, p i = q i

end Silmaril.PossibleString.Footprint
