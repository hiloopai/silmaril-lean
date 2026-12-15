module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqPoolRoCutLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws that are not laws of threads hold of pools
(notes/concurrent/theorems.md (T2), (L1), (L3))

The part of the laws for pools that mentions the laws `CLaw` and the interface of equations.  The
laws themselves, with the premises of validity, are in `Conc/EqPoolLawGhost.lean`,
`EqPoolLawComm.lean`, `EqPoolLawPeak.lean` and `Conc/EqPoolRoCut.lean`.

* `poolRoLaws`: `PoolRoLaws T (EffSem.std hE hI hW1 hL) 𝓔`, the three laws by an effect.  The premise
  of such a law, in `EqSem.Sat`, is that the read-only region is valid at its type and effect; its
  effect clause is what `PoolEqAt.discard`, `duplicate` and `commuteRo` take (`CEffReg.roReg`).
* `hIn_ofPool`: each law that is not a law of threads, for pools.  The bridge is
  `poolBridge` (`Conc/EqPoolBridge.lean`).
* `sat_ofPool_inner`: the equality of pools (`EqSem.pool`) has the laws that are not laws of
  threads.  The congruence for loops is `poolDaggerLe` (`Thread/PoolLoopCong7.lean`).
* `sat_ofPool_of_thr`: with the laws of threads and locks as a hypothesis, every law.

The hypotheses are those on the machine and the model ((W1), equivariance, no invented name,
local actions; and (W2), for the laws of `havoc` and of what is inhaled and exhaled at once) and
the axioms `Ax` of the model, which are a parameter.  The predicates of effects are those of the
model, `EffSem.std hE hI hW1 hL`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T}

/-- **The laws that hold by the effect `ro`, for pools**: `discard`, `duplicate`, `commute-ro`. -/
theorem poolRoLaws : PoolRoLaws T (EffSem.std hE hI hW1 hL) 𝓔 :=
  proof_poolRoLaws hE hI hW1 hL

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- **The laws that are not laws of threads, for pools.**  For each instance of such a law whose
two sides are valid, the pools of the two sides show the same at each part of the precondition. -/
theorem hIn_ofPool {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  proof_hIn_ofPool hE hI hW1 hL hW2 hAx hl hv hv'

/-- **The equality of pools has the laws that are not laws of threads and locks.** -/
theorem sat_ofPool_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P) :
    (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  (sat_pool_iff hE hI hW1 hL).2 fun hl hv hv' => hIn_ofPool hE hI hW1 hL hW2 hAx hl hv hv'

/-- The equality of pools has every law, from the laws of threads and locks. -/
theorem sat_ofPool_of_thr {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAt s s' P)
    (hThr : PoolThreadLaws T (EffSem.std hE hI hW1 hL) 𝓔) :
    (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true :=
  sat_ofPool hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL) hThr fun hl hv hv' =>
    hIn_ofPool hE hI hW1 hL hW2 hAx hl hv hv'

end Laws

end Ref

end SSA
