module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.StageLink.Batches

/-! Positive batches of Neel Krishnaswami's rounds.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}
  (c : X → Tree R (Y ⊕ X))

/-- Iterating any fixed, positive number of rounds gives the original loop. -/
theorem dagger_batch {n : ℕ} (hn : 0 < n) : dagger (rounds c n) = dagger c :=
  StageLink.Proofs.dagger_batch c hn

/-- The continuation agrees on both exits and feedback, even at unreachable states. -/
theorem go_rounds {n : ℕ} (hn : 0 < n) : go (rounds c n) = go c := by
  unfold go
  rw [dagger_batch c hn]

/-- An empty batch feeds the same state back silently forever. -/
theorem dagger_batch_zero (x : X) : dagger (rounds c 0) x = ⊥ :=
  StageLink.Proofs.dagger_zero c x

/-- Empty batches preserve the continuation exactly when all feedback diverges silently. -/
theorem go_rounds_zero_iff : go (rounds c 0) = go c ↔ ∀ x, dagger c x = ⊥ :=
  StageLink.Proofs.go_zero_iff c

end SSA.Tree
