module

public import Silmaril.SSA.ResetSimulation.Boundary.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Boundary

/-! Idempotence alone does not justify the abstract loop rule. New extension
of Neel Krishnaswami's §3.12 example. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResetSimulation.Boundary

open Nom ExecutionComparison.Choice

/-- A second reset does nothing, even as a tree. -/
theorem idempotent (x : State) : (reset x).bind reset = reset x :=
  Proofs.idempotent x

/-- The modified round ignores the input reset on every heap. -/
theorem square (x : State) (w : W) :
    M.out (modified x) w = M.out ((reset x).bind modified) w :=
  Proofs.square x w

/-- Both rounds are safe, the reset is total and the square holds in every frame. -/
theorem simHyp (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp step modified reset (emptyPart Unit) (emptyPart State) (emptyPart State) g D :=
  Proofs.simHyp g D hg

/-- Nevertheless the original loop can diverge and the reset loop entry cannot. -/
theorem lost_divergence (w : W) :
    M.out (Tree.dagger step (.inl ())) w ≠ M.out ((reset (.inl ())).bind (Tree.dagger step)) w :=
  Proofs.lost_divergence w

end SSA.ResetSimulation.Boundary
