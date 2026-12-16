module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPoolRoCutLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlgRev T}

/-- **The laws that hold by the effect `ro`, for pools**: `discard`, `duplicate`, `commute-ro`. -/
theorem poolRoLawsRev : PoolRoLawsRev T (EffSem.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLawsRev hE hI hW1 hL

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- **The laws that are not laws of threads, for pools.**  For each instance of such a law whose
two sides are valid, the pools of the two sides show the same at each part of the precondition. -/
theorem hIn_ofPoolRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → PoolEqAt s s' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLawRev 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : PoolEqAt s s' P :=
  proof_hIn_ofPoolRev hE hI hW1 hL hW2 hAx hl hv hv'

/-- **The equality of pools has the laws that are not laws of threads and locks.** -/
theorem sat_ofPool_innerRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → PoolEqAt s s' P) :
    (EqSemRev.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iffRev hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPoolRev hE hI hW1 hL hW2 hAx hl hv hv'

/-- The equality of pools has every law, from the laws of threads and locks. -/
theorem sat_ofPool_of_thrRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → PoolEqAt s s' P)
    (hThr : PoolThreadLawsRev T (EffSem.std hE hI hW1 hL) 𝓔) :
    (EqSemRev.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true :=
  sat_ofPoolRev hE hI hW1 hL (poolDaggerLeRev T hE hI hW1 hL) hThr fun hl hv hv' =>
    hIn_ofPoolRev hE hI hW1 hL hW2 hAx hl hv hv'

end Laws

end Ref

end SSA
