module

public import Silmaril.SSA.EqualCeiling.Example.Defs
public import Silmaril.SSA.UniformTotal.Levels.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs
import Silmaril.Proofs.SSA.EqualCeiling.Example

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.EqualCeiling.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open CoherentUnion.Example (T K R cycle)
open scoped Pointwise ProdAlg

noncomputable section

variable {m : WithTop ℕ} {n ℓ k : ℕ} {D : Finset ℕ} {Post : PostL T K}

/-- The token permits exactly one lockset and the same ceiling on each
holding. The lockset equals the actual held levels. Each input fits. -/
theorem entries (ne : ℓ ≠ k) (D : Finset ℕ) {q : LPart ℕ (Heap ℕ) T.Fml}
    (mem : q ∈ post m n ℓ k ()) :
    (∃ O, q.2 = Obs.obs m O ∧ HeldInv T.lvl q.1 O ∧ heldLevels T.lvl q.1 = (↑O : Set ℕ)) ∧
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 :=
  Proofs.entries ne D mem

/-- The other lock may remain held. The whole-lock equation cancels
the cycle and the upper tree returns the original holding. -/
theorem guarded_bound (ne : ℓ ≠ k) (key : ℓ ∈ D) (mem : guarded m n ℓ k ∈ Post ()) :
    Bounds Post D (cycle ℓ) (Tree.ret ()) (guarded m n ℓ k) :=
  Proofs.guarded_bound ne key mem

/-- The cycle itself restores the unheld half when its level is below the common ceiling. -/
theorem half_bound (lt : (n : WithTop ℕ) < m) (key : ℓ ∈ D) (mem : half m n ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (cycle ℓ) (half m n ℓ) :=
  Proofs.half_bound lt key mem

/-- Every candidate fails at one of the two holdings, even for arbitrary
exit assertions and a reservation fixed before choosing the tree. -/
theorem no_common (ne : ℓ ≠ k) (m : WithTop ℕ) (Post : PostL T K)
    (D : Finset ℕ) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds Post D (cycle ℓ) b (guarded m n ℓ k) ∧ Bounds Post D (cycle ℓ) b (half m n ℓ)) :=
  Proofs.no_common ne m Post D b

/-- Whenever n is below the common ceiling, A∪ fails for two singletons
with exact, different locksets in the standard heap. Taking n = 0
covers every positive ceiling, including top. -/
theorem counterexample (ne : ℓ ≠ k) (lt : (n : WithTop ℕ) < m) (s : Finset ℕ) :
    Uniform (post m n ℓ k) s (cycle ℓ) {guarded m n ℓ k} ∧
    Uniform (post m n ℓ k) s (cycle ℓ) {half m n ℓ} ∧
    Pointwise (post m n ℓ k) s (cycle ℓ) ({guarded m n ℓ k} ∪ {half m n ℓ}) ∧
    ¬ Uniform (post m n ℓ k) s (cycle ℓ) ({guarded m n ℓ k} ∪ {half m n ℓ}) :=
  Proofs.counterexample ne lt s

end
end SSA.Pool.EqualCeiling.Example
