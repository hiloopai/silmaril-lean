module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Std.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- Pool equality on the standard SC heap. -/
def poolEqRuns : EqSemRuns (thr 𝔸) :=
  EqSemRuns.pool (thr 𝔸) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16

end
end SC.Std

end SSA.Designated

namespace SSA.SC.Std
export _root_.SSA.Designated.SC.Std (poolEqRuns)
end SSA.SC.Std
