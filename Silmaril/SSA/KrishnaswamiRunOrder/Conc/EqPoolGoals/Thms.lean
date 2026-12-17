module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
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

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem sat_ofPool {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} (hThr : PoolThreadLaws T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → PoolEqAt s s' P) :
    (EqSem.ofPool T hE hI hW1 hL hdag).SatRun Es 𝓔 Ax true :=
  proof_sat_ofPool hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA.RunOrder
