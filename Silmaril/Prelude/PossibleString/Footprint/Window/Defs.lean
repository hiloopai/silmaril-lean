module

public import Silmaril.Prelude.Footprint.Interval.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs
public import Silmaril.Prelude.PossibleString.Window.Defs

/-!
# Footprints of windows

A window has two footprints:

* `declared w` is the range `[w.start, w.start + w.length)` that the window
  covers, whether or not it observed anything there;
* `ofWindow w` is its *actual* support: the coordinates whose value set is nonempty.
  Holes and the part of a read past the end of the data are not in it.

`clipWindow s w` keeps the start and length of `w` and empties the value sets
outside the scope `s`, so its declared range is unchanged and its actual support is
clipped to `s`. Reading a window from a restricted point is clipping the read
(`pointWindow_restrict`).

For strided windows, `declaredStrided w` is the set of sampled source coordinates
and `ofStridedWindow w` its actual support.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Window.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Footprint Silmaril.Interval

universe u

variable {α : Type u}

/-- The range a window covers, `[start, start + length)`. -/
def declared (w : Window α) : Footprint := ofInterval ⟨w.start, w.start + w.length⟩

/-- The coordinates at which a window observed a possible value. -/
def ofWindow (w : Window α) : Footprint := ⟨{i | ∃ j, w.coord j = i ∧ (w.values j).Nonempty}⟩

/-- Empty the value sets of a window outside a scope, keeping its start and length. -/
def clipWindow (s : Footprint) (w : Window α) : Window α :=
  ⟨w.start, w.length, fun j => {x | w.coord j ∈ s ∧ x ∈ w.values j}⟩

/-- The source coordinates a strided window samples. -/
def declaredStrided (w : StridedWindow α) : Footprint := ⟨{i | ∃ j, w.sourceCoord j = i}⟩

/-- The source coordinates at which a strided window observed a possible value. -/
def ofStridedWindow (w : StridedWindow α) : Footprint :=
  ⟨{i | ∃ j, w.sourceCoord j = i ∧ (w.values j).Nonempty}⟩

end Silmaril.PossibleString.Footprint
