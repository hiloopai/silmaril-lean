module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawGhost.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- `observe`.  Validity is not used for the hypothesis of the law along frames: the precondition
of the rule has `P[e/y]`. -/
theorem poolEqAt_observe9BA {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top))
    (hv : CValidReg9BA L (.observe A P r) R) (hv' : CValidReg9BA L (r.gsubst₁ e) R) :
    PoolEqAt9BA (.observe A P r) (r.gsubst₁ e) R :=
  AgreeAt9BA.poolEqAt hE hI hW1 hL
    (agreeAt_observe9BA hW1 e r hf hR) hv hv'

/-- `observe-discard`.  The law along frames asks nothing: the validity of the left side gives
what it needs. -/
theorem poolEqAt_observeDiscard9BA {L : LTyRD16 T.parts Γ l} {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTm9BA T Γ ξ l .reg)
    (hv : CValidReg9BA L (.observe A P r.wkG) R) (hv' : CValidReg9BA L r R) :
    PoolEqAt9BA (.observe A P r.wkG) r R :=
  AgreeAt9BA.poolEqAt hE hI hW1 hL (agreeAt_observeDiscard9BA hW1 P r) hv hv'

end Laws

end Ref

end SSA
