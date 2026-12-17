module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolRLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRLaw.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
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

variable {𝓔 : CEffAlg T}

include hnb

/-- **The laws that hold by the effect `ro`, for pools on runs**: `discard`, `duplicate`,
`commute-ro`. -/
theorem poolRoLaws : PoolRoLaws T (EffSem.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLaws hE hI hW1 hnb hL

/-- **The laws that are not laws of threads, for pools on runs.**  For each instance of such a law
whose two sides are valid, the pools of the two sides are equal on runs at each part of the
precondition. -/
theorem hIn_ofPool {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → Designated.SC.PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.ValidSeg (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : Designated.SC.PoolEqAtR s s' P :=
  proof_hIn_ofPool hE hI hW1 hnb hL hAx hl hv hv'

/-- **The equality of pools on runs has the laws that are not laws of threads and locks**, where no
action of the model is blocked. -/
theorem sat_ofPool_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → Designated.SC.PoolEqAtR s s' P) :
    SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iff hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPool hE hI hW1 hnb hL hAx hl hv hv'

/-- **Every law, for pools on runs**, from the goals for the laws of threads and locks: for each
instance whose two sides are valid, the pools of the two sides are equal on runs at each part of the
precondition. -/
theorem poolEqAt_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → Designated.SC.PoolEqAtR s s' P)
    (hThr : PoolThreadLaws T (EffSem.std hE hI hW1 hL) 𝓔)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.ValidSeg (EffSem.std hE hI hW1 hL)) true L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : Designated.SC.PoolEqAtR s s' P :=
  poolEqAt_ofLaws hThr (fun hl hv hv' => hIn_ofPool hE hI hW1 hnb hL hAx hl hv hv') hl hv hv'

/-- **The equality of pools on runs has every law**, those of threads and locks too, from the goals
for them, where no action of the model is blocked. -/
theorem sat_ofPool {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → Designated.SC.PoolEqAtR s s' P)
    (hThr : PoolThreadLaws T (EffSem.std hE hI hW1 hL) 𝓔) :
    SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true :=
  (sat_pool_iff hE hI hW1 hL).2 fun hl hv hv' =>
    poolEqAt_law hE hI hW1 hnb hL hAx hThr hl hv hv'

end Laws

end Ref

end SSA.Vff77e904
