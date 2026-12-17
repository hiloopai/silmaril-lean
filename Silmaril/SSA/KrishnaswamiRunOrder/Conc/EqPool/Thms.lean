module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPool.lean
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
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

/-- **What the laws ask of pools.**  The equality of pools satisfies the laws if and only if, for
each instance of a law whose two sides are valid, the pools of the two sides show the same at
each part of the precondition. -/
theorem sat_ofPool_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSem.ofPool T hE hI hW1 hL hdag).SatRun Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
        PoolEqAt r r' P :=
  proof_sat_ofPool_iff hE hI hW1 hL hdag

end Laws

end Ref

end SSA.RunOrder
