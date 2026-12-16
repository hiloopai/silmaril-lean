module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqPoolRoCutLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg9BA T}

/-- **The laws that hold by the effect `ro`, for pools**: `discard`, `duplicate`, `commute-ro`. -/
theorem poolRoLaws9BA : PoolRoLaws9BA T (EffSemD16.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLaws9BA hE hI hW1 hL

/-- **The laws that are not laws of threads, for pools.**  For each instance of such a law whose
two sides are valid, the pools of the two sides show the same at each part of the precondition. -/
theorem hIn_ofPool9BA {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → PoolEqAt9BA s s' P)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}
    (hl : CLaw9BA 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : PoolEqAt9BA s s' P :=
  proof_hIn_ofPool9BA hE hI hW1 hL hAx hl hv hv'

/-- **The equality of pools has the laws that are not laws of threads and locks.** -/
theorem sat_ofPool_inner9BA {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → PoolEqAt9BA s s' P) :
    (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iff9BA hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPool9BA hE hI hW1 hL hAx hl hv hv'

/-- The equality of pools has every law, from the laws of threads and locks. -/
theorem sat_ofPool_of_thr9BA {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → PoolEqAt9BA s s' P)
    (hThr : PoolThreadLaws9BA T (EffSemD16.std hE hI hW1 hL) 𝓔) :
    (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true :=
  sat_ofPool9BA hE hI hW1 hL (poolDaggerLeD16 T hE hI hW1 hL) hThr fun hl hv hv' =>
    hIn_ofPool9BA hE hI hW1 hL hAx hl hv hv'

end Laws

end Ref

end SSA
