module

public import Silmaril.SSA.CoherentUnion.Example.Defs

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.EqualCeiling.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open CoherentUnion.Example (T K R cycle)
open scoped Pointwise ProdAlg

noncomputable section

/-- The lock at ℓ has level n and protects the empty part. -/
def target (n : ℕ) : T.Fml := ⟨.emp, n⟩

/-- Whole unheld ℓ and a distinct whole held k, both protecting emp.
The token records exactly the level of k, which is zero. -/
def guarded (m : WithTop ℕ) (n ℓ k : ℕ) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell2 (Heap ℕ) ℓ (LCell.full false (target n)) k (LCell.full true R), .obs m {0})

/-- Unheld half of ℓ, with nothing held and the same ceiling. -/
def half (m : WithTop ℕ) (n ℓ : ℕ) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell (Heap ℕ) ℓ (halfCell false (target n)), .obs m ∅)

/-- At the sole exit, permit exactly the two input holdings. -/
def post (m : WithTop ℕ) (n ℓ k : ℕ) : PostL T K := fun _ => {guarded m n ℓ k} ∪ {half m n ℓ}

end
end SSA.Pool.EqualCeiling.Example
