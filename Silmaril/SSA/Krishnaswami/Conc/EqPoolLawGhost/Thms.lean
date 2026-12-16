module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawGhost.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations, for pools: `observe`, `exhale-weaken`, `new-discard`
(notes/concurrent/equations.md 4.8; theorems.md (L1))

Each law is that the two regions are two trees of the model that agree along frames, before one
continuation (`agreeAt_observe`, … of `Conc/LawAgree.lean`, from the laws along frames of
`Par/GhostAlong.lean`), read for pools by the bridge (`poolBridge`) and sequencing on the left
(`AgreeAt.poolEqAt`, which is `poolEqAt_of_agree`).

* `poolEqAt_observe`, `poolEqAt_exhaleWeaken`, `poolEqAt_newDiscard`.
-/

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
theorem poolEqAt_observe {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : CValidReg L (.observe A P r) R) (hv' : CValidReg L (r.subst₁ e) R) :
    PoolEqAt (.observe A P r) (r.subst₁ e) R :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_observe hW1 e r hf hR) hv hv'

/-- `exhale-weaken`.  Validity is not used for the hypothesis of the law along frames: the
precondition of the rule has `P[e/y]`. -/
theorem poolEqAt_exhaleWeaken {L : LTyR T.parts Γ l} {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate)
    (hv : CValidReg L (.exhale A P' r) ((liftA T (P.subst e)).star F))
    (hv' : CValidReg L (.exhale A P r) ((liftA T (P.subst e)).star F)) :
    PoolEqAt (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_exhaleWeaken hW1 e r hPP' hd') hv hv'

/-- `new-discard`.  The law along frames asks nothing of the part. -/
theorem poolEqAt_newDiscard {L : LTyR T.parts Γ l} {P : CAssn T Γ} (r : CTm T Γ l .reg)
    (hv : CValidReg L (.new r.wk) P) (hv' : CValidReg L r P) : PoolEqAt (.new r.wk) r P :=
  AgreeAt.poolEqAt (poolBridge T hE hI hW1) hE hI hW1 hL
    (agreeAt_newDiscard hW1 r) hv hv'

end Laws

end Ref

end SSA
