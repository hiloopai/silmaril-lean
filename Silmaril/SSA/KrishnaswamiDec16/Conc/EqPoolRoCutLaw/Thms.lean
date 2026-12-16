module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolRoCutLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlgD16 T}

/-- **The laws that hold by the effect `ro`, for pools**: `discard`, `duplicate`, `commute-ro`. -/
theorem poolRoLawsD16 : PoolRoLawsD16 T (EffSemD16.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLawsD16 hE hI hW1 hL

/-- **The laws that are not laws of threads, for pools.**  For each instance of such a law whose
two sides are valid, the pools of the two sides show the same at each part of the precondition. -/
theorem hIn_ofPoolD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → PoolEqAtD16 s s' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hl : CLawD16 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : PoolEqAtD16 s s' P :=
  proof_hIn_ofPoolD16 hE hI hW1 hL hAx hl hv hv'

/-- **The equality of pools has the laws that are not laws of threads and locks.** -/
theorem sat_ofPool_innerD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → PoolEqAtD16 s s' P) :
    (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iffD16 hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPoolD16 hE hI hW1 hL hAx hl hv hv'

/-- The equality of pools has every law, from the laws of threads and locks. -/
theorem sat_ofPool_of_thrD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → PoolEqAtD16 s s' P)
    (hThr : PoolThreadLawsD16 T (EffSemD16.std hE hI hW1 hL) 𝓔) :
    (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true :=
  sat_ofPoolD16 hE hI hW1 hL (poolDaggerLeD16 T hE hI hW1 hL) hThr fun hl hv hv' =>
    hIn_ofPoolD16 hE hI hW1 hL hAx hl hv hv'

end Laws

end Ref

end SSA
