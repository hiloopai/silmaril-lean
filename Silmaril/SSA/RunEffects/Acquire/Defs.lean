module

public import Silmaril.SSA.RunEffects.Typing.Defs

/-!
# Effect of a lock acquisition

Decision 71 of Neel Krishnaswami's *ssa-v2*. Use this generator in
the direct `Fx` judgement. The earlier `CEffAlg.not_acquire1` field
forbids all predicates on its whole-lock generator.
-/

@[expose] public section

namespace SSA.RunEffects

/-- For a legal positive fraction, promise progress only at the whole lock. -/
def acquireFx (x : ℚ) : Fx := ⟨False, False, x = 1⟩

end SSA.RunEffects
