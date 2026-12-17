module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms

/-!
# Unrestricted semantic uniformity on the standard SC heap

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Finite sets of outcomes for the actual heap with binary choice. -/
theorem finiteOutcomes : Pool.RunLimit.FiniteOutcomes (model 𝔸).Mt :=
  fun a w _ h => thread_choices a w h

/-- A necessary obstruction for the very law used by the standard
soundness theorem. Validity is only on runs. -/
theorem unif_obstruction (bad : ¬ (poolEqRuns 𝔸).Unif) : MarkedObstruction (poolEqRuns 𝔸) :=
  obstruction equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes bad

end SSA.Designated.SC.Std
