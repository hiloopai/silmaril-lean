module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqPoolBridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions that are valid and are two trees of the model that agree along frames, before one
continuation, show the same as pools at each part of the precondition.  The agreement may use
that the two trees of the model are safe as thread trees with the part. -/
theorem AgreeAt9BA.poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}
    {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : AgreeAt9BA s s' P) (hv : CValidReg9BA L s P)
    (hv' : CValidReg9BA L s' P) : PoolEqAt9BA s s' P :=
  AgreeAt9BA.proof_poolEqAt hE hI hW1 hL h hv hv'

end Ref

end SSA
