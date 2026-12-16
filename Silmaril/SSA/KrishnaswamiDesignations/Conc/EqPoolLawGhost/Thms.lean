module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolLawGhost.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- `observe`.  Validity is not used for the hypothesis of the law along frames: the precondition
of the rule has `P[e/y]`. -/
theorem poolEqAt_observe {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : CValidReg L (.observe A P r) R) (hv' : CValidReg L (r.gsubst₁ e) R) :
    PoolEqAt (.observe A P r) (r.gsubst₁ e) R :=
  AgreeAt.poolEqAt hE hI hW1 hL
    (agreeAt_observe hW1 e r hf hR) hv hv'

/-- `observe-discard`.  The law along frames asks nothing: the validity of the left side gives
what it needs. -/
theorem poolEqAt_observeDiscard {L : LTyR T.parts Γ l} {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.observe A P r.wkG) R) (hv' : CValidReg L r R) :
    PoolEqAt (.observe A P r.wkG) r R :=
  AgreeAt.poolEqAt hE hI hW1 hL (agreeAt_observeDiscard hW1 P r) hv hv'

end Laws

end Ref

end SSA.Designated
