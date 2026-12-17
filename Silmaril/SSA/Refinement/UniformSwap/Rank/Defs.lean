module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/-!
# Well-founded tests of observer marks

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

/-- A well-founded demand on marks. A family must be met from the
same state, though different members may use different runs. -/
inductive Test : Type (u + 1)
  | more (next : Test)
  | all (I : Type u) (tests : I → Test)

/-- Before each required mark the scheduler may take any finite path. -/
def Pass (U : Sys Z) : Test.{u} → Z → Prop
  | .more k, s => ∃ v w, U.Reach s v ∧ U.move v true w ∧ Pass U k w
  | .all _ ks, s => ∀ i, Pass U (ks i) s

/-- A single branch with `n` marks. -/
def count : Nat → Test.{u}
  | 0 => .all PEmpty PEmpty.elim
  | n + 1 => .more (count n)

/-- A state meets every well-founded demand that the first state meets. -/
def Below (U : Sys Z) (s : Z) (V : Sys Z') (t : Z') : Prop :=
  ∀ k : Test.{u}, Pass U k s → Pass V k t

end SSA.Sys.MarkRank
