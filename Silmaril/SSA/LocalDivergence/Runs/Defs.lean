module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.LocalDivergence.Outcomes.Thms

/-!
# The choices of a scheduled thread

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.RunLimit

variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} [NomSepAlg 𝔸 W]
  [∀ k, Nom.Nominal 𝔸 (S.Ret k)]

/-- Every defined base step has finitely many outcomes modulo renaming
of its freshly bound names. Undefined steps are allowed. -/
def FiniteOutcomes (M : Machine 𝔸 S W) : Prop :=
  ∀ a w O, M.step a w = some O → O.Finite

end SSA.Pool.RunLimit
