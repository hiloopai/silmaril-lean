module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.LawAgree.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.EqPoolBridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridge.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The bridge, (P9) (a).** -/
theorem poolBridge (T : ThrModel I.toInterpretation) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridge T :=
  proof_poolBridge T hE hI hW1

variable {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions that are valid and are two trees of the model that agree along frames, before one
continuation, show the same as pools at each part of the precondition.  The agreement may use
that the two trees of the model are safe as thread trees with the part. -/
theorem _root_.SSA.Interpreted.SC.AgreeAt.poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAt s s' P) (hv : CValidReg L s P)
    (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  _root_.SSA.Interpreted.SC.AgreeAt.proof_poolEqAt hE hI hW1 hL h hv hv'

end Ref

end SSA.Interpreted
