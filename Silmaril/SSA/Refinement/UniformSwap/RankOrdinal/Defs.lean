module

public import Mathlib.SetTheory.Ordinal.Rank
public import Silmaril.SSA.Refinement.UniformSwap.RankGap.Defs

/-!
# Ordinal heights of well-founded mark tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

/-- One mark after an arbitrary finite path, oriented for accessibility. -/
def Next (U : Sys Z) (t s : Z) : Prop := ∃ v, U.Reach s v ∧ U.move v true t

/-- A demand's ordinal height. A mark takes the successor of the
height of its suffix. A family takes the supremum, including zero. -/
noncomputable def height : Test.{u} → Ordinal.{u}
  | .more k => Order.succ (height k)
  | .all _ ks => ⨆ i, height (ks i)

end SSA.Sys.MarkRank
