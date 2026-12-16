module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolRoCutR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRLaw.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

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

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

section Six

include hE hI hW1 hnb hL

/-- `observe`, on runs. -/
theorem poolEqAtR_observe {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : CValidReg L (.observe A P r) R) (hv' : CValidReg L (r.gsubst₁ e) R) :
    PoolEqAtR (.observe A P r) (r.gsubst₁ e) R :=
  proof_poolEqAtR_observe hE hI hW1 hnb hL e r hf hR hv hv'

/-- `observe-discard`, on runs. -/
theorem poolEqAtR_observeDiscard {L : LTyR T.parts Γ l} {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.observe A P r.wkG) R) (hv' : CValidReg L r R) :
    PoolEqAtR (.observe A P r.wkG) r R :=
  proof_poolEqAtR_observeDiscard hE hI hW1 hnb hL P r hv hv'

/-- **`discard`, on runs.**  The region that is left out is read-only, and valid in the total mode:
its first segment ends. -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.discard {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Lc : LTyR T.parts Γ (.arr A)} {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T Γ ξ l .reg)
    (hro : CRoReg c P) (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    PoolEqAtR (.slet (.lam r.wk) c) r P :=
  _root_.SSA.Designated.SC.PoolEqAtR.proof_discard hE hI hW1 hnb hL r hro htot hv hv'

/-- **`duplicate`, on runs.** -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.duplicate {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAtR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  _root_.SSA.Designated.SC.PoolEqAtR.proof_duplicate hE hI hW1 hnb hL r hro hv hv'

/-- **`commute-ro`, on runs.** -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.commuteRo {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {c₁ : CTm T Γ ξ (.arr A) .reg} {c₂ : CTm T Γ ξ (.arr B) .reg}
    (r : CTm T (B :: A :: Γ) ξ.c.c l .reg)
    (hro₁ : CRoReg c₁ P) (hro₂ : CRoReg c₂ P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    PoolEqAtR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P :=
  _root_.SSA.Designated.SC.PoolEqAtR.proof_commuteRo hE hI hW1 hnb hL r hro₁ hro₂ hv hv'

end Six

variable {𝓔 : CEffAlg T}

include hnb

/-- **The laws that hold by the effect `ro`, for pools on runs**: `discard`, `duplicate`,
`commute-ro`. -/
theorem poolRoLawsR : PoolRoLawsR T (EffSem.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLawsR hE hI hW1 hnb hL

/-- **The laws that are not laws of threads, for pools on runs.**  For each instance of such a law
whose two sides are valid, the pools of the two sides are equal on runs at each part of the
precondition. -/
theorem hIn_ofPoolR {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P :=
  proof_hIn_ofPoolR hE hI hW1 hnb hL hAx hl hv hv'

/-- **The equality of pools on runs has the laws that are not laws of threads and locks**, where no
action of the model is blocked. -/
theorem sat_ofPoolR_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P) :
    (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_poolR_iff hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPoolR hE hI hW1 hnb hL hAx hl hv hv'

/-- **Every law but `acquire-acquire`, for pools on runs**, from the goals for the laws of threads and
locks: for each instance whose two sides are valid, the pools of the two sides are equal on runs at
each part of the precondition. -/
theorem poolEqAtR_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    (hThr : PoolThreadLawsR T (EffSem.std hE hI hW1 hL) 𝓔)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) true L s s' P)
    (hna : ¬ IsAcquireAcquire s s') (hv : CValidReg L s P) (hv' : CValidReg L s' P) :
    PoolEqAtR s s' P :=
  poolEqAtR_ofLaws hThr (fun hl hv hv' => hIn_ofPoolR hE hI hW1 hnb hL hAx hl hv hv') hl hna hv hv'

end Laws

end Ref

end SSA.Designated
