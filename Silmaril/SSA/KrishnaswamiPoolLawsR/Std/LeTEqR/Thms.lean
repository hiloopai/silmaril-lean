module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLawsR.Std.LeTEqR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEqR.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The two readings of `lockL ≤ lockLR`, with the equality of pools on runs. -/
theorem lockL_le_poolR_not_teq :
    CEqReg (poolEqR 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  proof_lockL_le_poolR_not_teq

/-- **`lockL ≤ lockLR` holds of the equality of pools on runs.** -/
theorem lockL_le_poolR :
    CEqReg (poolEqR 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_poolR_not_teq.1

end

end SC.Std

end SSA.Designated
