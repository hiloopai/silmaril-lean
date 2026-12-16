module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A product of two precise formulas is precise. -/
theorem isem_precise_star_via_vstar {A B : IFml 𝔸} (hA : RPrecise isem A) (hB : RPrecise isem B) :
    RPrecise (isem (𝔸 := 𝔸)) (IFml.star A B) := fun V z _ _ hp hp' hs hs' =>
  vstar_precise (fun a a' => hA V z a a') (fun b b' => hB V z b b') hp hp' hs hs'

end Atomic.CASUse

end RAV

end SSA
