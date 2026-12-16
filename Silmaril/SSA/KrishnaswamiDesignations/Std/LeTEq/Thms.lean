module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.LeTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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

/-- `lockL` is valid from `⊤`. -/
theorem lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top :=
  proof_lockL_valid

/-- `lockLR` is valid from `⊤`. -/
theorem lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top :=
  proof_lockLR_valid

/-- **The continuations are in `≤`**, in equality at a type, at any precondition:
`exit (ιl ()) ≤ exit (ιl ()) ⊕ exit (ιr ())`. -/
theorem exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  proof_exitL_le_teq P

/-- The two readings of `lockL ≤ lockLR`. -/
theorem lockL_le_pool_not_teq :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  proof_lockL_le_pool_not_teq

/-- **`lockL ≤ lockLR` holds of the equality of pools.** -/
theorem lockL_le_pool :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.1

/-- **`lockL ≤ lockLR` does not hold of equality at a type.** -/
theorem lockL_not_le_teq :
    ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.2

end

end SC.Std

end SSA.Designated
