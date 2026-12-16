module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawGhost.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- `observe`.  Validity is not used for the hypothesis of the law along frames: the precondition
of the rule has `P[e/y]`. -/
theorem poolEqAt_observeRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : CValidRegRev L (.observe A P r) R) (hv' : CValidRegRev L (r.subst₁ e) R) :
    PoolEqAt (.observe A P r) (r.subst₁ e) R :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_observeRev hW1 e r hf hR) hv hv'

/-- `exhale-weaken`.  Validity is not used for the hypothesis of the law along frames: the
precondition of the rule has `P[e/y]`. -/
theorem poolEqAt_exhaleWeakenRev {L : LTyR T.parts Γ l} {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate)
    (hv : CValidRegRev L (.exhale A P' r) ((liftA T (P.subst e)).star F))
    (hv' : CValidRegRev L (.exhale A P r) ((liftA T (P.subst e)).star F)) :
    PoolEqAt (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_exhaleWeakenRev hW1 e r hPP' hd') hv hv'

/-- `new-discard`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newDiscardRev {L : LTyR T.parts Γ l} {P : CAssn T Γ} (r : CTm T Γ l .reg)
    (hv : CValidRegRev L (.new r.wk) P) (hv' : CValidRegRev L r P) : PoolEqAt (.new r.wk) r P :=
  AgreeAtRev.poolEqAt (poolBridgeRev T hE hI hW1) hE hI hW1 hL
    (agreeAt_newDiscardRev hW1 r) hv hv'

end Laws

end Ref

end SSA
