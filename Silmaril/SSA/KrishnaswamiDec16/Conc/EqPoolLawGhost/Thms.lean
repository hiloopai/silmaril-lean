module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawGhost.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- `observe`.  Validity is not used for the hypothesis of the law along frames: the precondition
of the rule has `P[e/y]`. -/
theorem poolEqAt_observeD16 {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTmD16 T (A :: Γ) l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top))
    (hv : CValidRegD16 L (.observe A P r) R) (hv' : CValidRegD16 L (r.subst₁ e) R) :
    PoolEqAtD16 (.observe A P r) (r.subst₁ e) R :=
  AgreeAtD16.poolEqAt hE hI hW1 hL
    (agreeAt_observeD16 hW1 e r hf hR) hv hv'

/-- `observe-discard`.  The law along frames asks nothing: the validity of the left side gives
what it needs. -/
theorem poolEqAt_observeDiscard {L : LTyRD16 T.parts Γ l} {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTmD16 T Γ l .reg)
    (hv : CValidRegD16 L (.observe A P r.wk) R) (hv' : CValidRegD16 L r R) :
    PoolEqAtD16 (.observe A P r.wk) r R :=
  AgreeAtD16.poolEqAt hE hI hW1 hL (agreeAt_observeDiscard hW1 P r) hv hv'

end Laws

end Ref

end SSA
