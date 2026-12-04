module

public import Silmaril.Prelude.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Agreement.Defs

/-!
# Footprints of set-valued points

The adapter from `PossibleString.Point` to `Footprint`.

* `ofSupport p` is the *actual* support of `p`: the coordinates whose value set is
  nonempty. A declared range or a logical end does not enter it; a hole (an empty
  value set) inside a range is not in the support.
* Restriction and agreement are the generic ones of `PossibleString.Agreement`,
  applied to the address set of a footprint: `restrict s.cells p` keeps the cells of
  `p` inside `s` and empties the others, and `AgreeOn s.cells p q` says the points
  have the same value set at every address of `s`. This module defines no second
  restriction or agreement.
* `erase s p` is `restrict sᶜ.cells p`: it empties the cells inside `s`.
* `overwrite s q p` takes every cell inside `s` from `q` and every other cell from `p`.
  Holes of `q` inside `s` are copied too, so they erase the cells of `p` there.
* `patch q p` takes the cells where `q` is nonempty from `q` and every other cell
  from `p`: a hole of `q` preserves `p`. It is `overwrite` over the support of `q`.

These are pointwise set constructions, not executable reads.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Point.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Footprint

universe u

variable {α : Type u}

/-- The coordinates at which a point has a possible value. -/
def ofSupport (p : Point α) : Footprint := ⟨support p⟩

/-- Empty the cells inside the scope and keep the others. -/
noncomputable def erase (s : Footprint) (p : Point α) : Point α := restrict sᶜ.cells p

/-- Take every cell inside the scope from `q`, holes included, and every other cell
from `p`. -/
noncomputable def overwrite (s : Footprint) (q p : Point α) : Point α :=
  pointSup (restrict s.cells q) (Silmaril.PossibleString.Footprint.erase s p)

/-- Take the cells where `q` is nonempty from `q` and every other cell from `p`. -/
noncomputable def patch (q p : Point α) : Point α := Silmaril.PossibleString.Footprint.overwrite (ofSupport q) q p

end Silmaril.PossibleString.Footprint
