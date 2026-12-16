module

public import Silmaril.SSA.KrishnaswamiValidity.Std.LeTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `lockL` is valid from `⊤`. -/
theorem Graded.lockL_valid : CValidReg9BA ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top :=
  Graded.proof_lockL_valid

/-- `lockLR` is valid from `⊤`. -/
theorem Graded.lockLR_valid : CValidReg9BA ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top :=
  Graded.proof_lockLR_valid

/-- **The continuations are in `≤`**, in equality at a type, at any precondition:
`exit (ιl ()) ≤ exit (ιl ()) ⊕ exit (ιr ())`. -/
theorem Graded.exitL_le_teq (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    TEqAt9BA (ltyTop (𝔸 := 𝔸)).wk (CTm9BA.choice exitL (CTm9BA.choice exitL exitR))
      (CTm9BA.choice exitL exitR) P :=
  Graded.proof_exitL_le_teq P

end

end Std

end SSA
