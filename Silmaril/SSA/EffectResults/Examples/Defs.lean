module

public import Silmaril.SSA.EffectResults.Thms
public import Silmaril.SSA.ClosedPoolSafety.Examples.Thms

/-! Closed countermodels in Neel Krishnaswami's standard heap calculus. -/

@[expose] public section

namespace SSA.EffectResults

open Ref SSA.Std

/-- Run Krishnaswami's two-way choice and return the tag. -/
noncomputable def choose {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    CTm (thr 𝔸) [] (.arr (.sum .unit .unit)) .reg :=
  .op SEOp.ch .unit (.app .stoup (.var .z))

end SSA.EffectResults
