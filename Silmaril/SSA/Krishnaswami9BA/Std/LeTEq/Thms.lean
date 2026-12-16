module

public import Silmaril.SSA.Krishnaswami9BA.Std.LeTEq.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/LeTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `lockL` is valid from `⊤`. -/
theorem lockL_valid : CValidReg9BA ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top :=
  proof_lockL_valid

/-- `lockLR` is valid from `⊤`. -/
theorem lockLR_valid : CValidReg9BA ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top :=
  proof_lockLR_valid

/-- **The continuations are in `≤`**, in equality at a type, at any precondition:
`exit (ιl ()) ≤ exit (ιl ()) ⊕ exit (ιr ())`. -/
theorem exitL_le_teq (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    TEqAt9BA (ltyTop (𝔸 := 𝔸)).wk (CTm9BA.choice exitL (CTm9BA.choice exitL exitR))
      (CTm9BA.choice exitL exitR) P :=
  proof_exitL_le_teq P

/-- The two readings of `lockL ≤ lockLR`. -/
theorem lockL_le_pool_not_teq :
    CEqReg9BA (poolEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top ∧
      ¬ CEqReg9BA (teqEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top :=
  proof_lockL_le_pool_not_teq

/-- **`lockL ≤ lockLR` holds of the equality of pools.** -/
theorem lockL_le_pool :
    CEqReg9BA (poolEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top :=
  lockL_le_pool_not_teq.1

/-- **`lockL ≤ lockLR` does not hold of equality at a type.** -/
theorem lockL_not_le_teq :
    ¬ CEqReg9BA (teqEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top :=
  lockL_le_pool_not_teq.2

end

end Std

end SSA
