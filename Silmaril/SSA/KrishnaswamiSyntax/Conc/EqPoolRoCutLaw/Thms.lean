module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.EqPoolRoCutLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRoCutLaw.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T}

/-- **The laws that hold by the effect `ro`, for pools**: `discard`, `duplicate`, `commute-ro`. -/
theorem poolRoLaws : PoolRoLaws T (EffSem.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLaws hE hI hW1 hL

/-- **The laws that are not laws of threads, for pools.**  For each instance of such a law whose
two sides are valid, the pools of the two sides show the same at each part of the precondition. -/
theorem hIn_ofPool {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  proof_hIn_ofPool hE hI hW1 hL hAx hl hv hv'

/-- **The equality of pools has the laws that are not laws of threads and locks.** -/
theorem sat_ofPool_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P) :
    (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iff hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPool hE hI hW1 hL hAx hl hv hv'

/-- The equality of pools has every law, from the laws of threads and locks. -/
theorem sat_ofPool_of_thr {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P)
    (hThr : PoolThreadLaws T (EffSem.std hE hI hW1 hL) 𝓔) :
    (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true :=
  sat_ofPool hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL) hThr fun hl hv hv' =>
    hIn_ofPool hE hI hW1 hL hAx hl hv hv'

end Laws

end Ref

end SSA.Interpreted
