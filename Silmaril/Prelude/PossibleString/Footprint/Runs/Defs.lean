module

public import Silmaril.Prelude.PossibleString.Footprint.Interval.Defs
public import Silmaril.Prelude.PossibleString.Runs.Defs

/-!
# Footprints of run lists

The adapter from `PossibleString.Runs` to `Footprint`. `ofRuns runs` has the points
covered by a run list; its membership is decided from the run endpoints.

Every finite footprint is `ofRuns` of exactly one canonical run list, its maximal
runs (`Footprint.exists_unique_runs`). `toRuns f h` names that list. It is
noncomputable, because a footprint's set carries no enumeration; executable run
lists come from finite constructors (`Runs.ofFinset`, `Runs.normalize`). A hole
between two runs of a canonical list is not in the footprint.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Runs.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

/-- The footprint covered by a run list. -/
def ofRuns (runs : List Interval) : Footprint := ⟨Runs.toSet runs⟩

instance (runs : List Interval) (x : Nat) : Decidable (x ∈ ofRuns runs) :=
  inferInstanceAs (Decidable (Runs.Covers runs x))

/-- The maximal runs of a finite footprint. -/
noncomputable def toRuns (f : Footprint) (h : f.Finite) : List Interval :=
  Runs.ofFinset (f.toFinset h)

end Silmaril.PossibleString.Footprint
