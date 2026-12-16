module

public import Silmaril.SSA.ExecutionComparison.Inhale.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Inhale

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Inhale

open Nom SepAlg Machine

/-- The unrestricted machine still respects permutations. -/
theorem equivariant : old.Equivariant :=
  Proofs.equivariant

/-- Allocating then freeing a temporary cell agrees with returning unit everywhere. -/
theorem temporary (w : W) : old.out temp w = old.out (Tree.ret Tick.tick) w :=
  Proofs.temporary w

/-- Theory §3.5. The unrestricted inhale can return the name bound by the prefix. -/
theorem observable (w : W) : old.out (temp.bind reveal) w ≠ old.out (reveal Tick.tick) w :=
  Proofs.observable w

end SSA.ExecutionComparison.Inhale
