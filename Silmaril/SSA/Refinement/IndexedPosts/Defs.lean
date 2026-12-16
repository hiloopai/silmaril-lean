module

public import Mathlib.Data.Finset.Card

/-! A test for the return clause of Neel Krishnaswami's proposed
run validity in *ssa-v2*, concurrent/invariant-safety.md §1.1 at a2ebf544.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.Refinement.IndexedPosts

universe u

/-- A monotone, permutation-invariant postcondition that ignores both
the returned value and the part. -/
def atLeast {A Y : Type u} (n : ℕ) (D : Finset A) : Set Y := {_y | n ≤ D.card}

end SSA.Refinement.IndexedPosts
