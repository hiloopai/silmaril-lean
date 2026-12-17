module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRoCutLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqPoolRLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRLaw.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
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
    (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_poolR_iff hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPoolR hE hI hW1 hnb hL hAx hl hv hv'

/-- **Every law, for pools on runs**, from the goals for the laws of threads and locks: for each
instance whose two sides are valid, the pools of the two sides are equal on runs at each part of the
precondition. -/
theorem poolEqAtR_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    (hThr : PoolThreadLawsR T (EffSem.std hE hI hW1 hL) 𝓔)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) true L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P :=
  poolEqAtR_ofLaws hThr (fun hl hv hv' => hIn_ofPoolR hE hI hW1 hnb hL hAx hl hv hv') hl hv hv'

/-- **The equality of pools on runs has every law**, those of threads and locks too, from the goals
for them, where no action of the model is blocked. -/
theorem sat_ofPoolR {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    (hThr : PoolThreadLawsR T (EffSem.std hE hI hW1 hL) 𝓔) :
    (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true :=
  (sat_poolR_iff hE hI hW1 hL).2 fun hl hv hv' =>
    poolEqAtR_law hE hI hW1 hnb hL hAx hThr hl hv hv'

end Laws

end Ref

end SSA.RunOrder
