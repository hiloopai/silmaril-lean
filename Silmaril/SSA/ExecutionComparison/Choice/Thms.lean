module

public import Silmaril.SSA.ExecutionComparison.Choice.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Choice

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Choice

open Nom SepAlg Machine

/-- The one-round simulation equation holds on every heap. -/
theorem square (w : W) : M.out ((coin ()).bind (hat choose)) w = M.out ((choose ()).bind down) w :=
  Proofs.square w

/-- All triple, support, safety and simulation premises hold for every frame. -/
theorem simulation (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp coin down choose (emptyPart Unit) (emptyPart Unit) (emptyPart Count) g D :=
  Proofs.simulation g D hg

/-- The second loop is pure and always returns. -/
theorem countdown (n : Count) : Tree.dagger down n = Tree.ret () :=
  Proofs.countdown n

/-- Choosing to continue on every round gives an infinite run. -/
theorem unbounded (w : W) : M.Diverges (Tree.dagger coin ()) w :=
  Proofs.unbounded w

/-- Theory §3.12. Totality of the change of state and progress of the second body do not suffice. -/
theorem lost_divergence (w : W) :
    M.out (Tree.dagger coin ()) w ≠ M.out ((choose ()).bind (Tree.dagger down)) w :=
  Proofs.lost_divergence w

end SSA.ExecutionComparison.Choice
