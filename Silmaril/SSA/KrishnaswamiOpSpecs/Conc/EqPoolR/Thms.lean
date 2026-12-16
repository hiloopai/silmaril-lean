module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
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
  (hL : ∀ a, I.mach.LocalAct a)

/-- An equation holds of the equality of pools on runs if and only if both sides are valid, their
pools show the same, and each is stuck where the other is. -/
theorem ceqReg_poolR_iff {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  proof_ceqReg_poolR_iff hE hI hW1 hL

/-- An equation of the equality of pools on runs is one of the equality of pools. -/
theorem ceqReg_pool_of_poolR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P) :
    CEqReg (EqSem.pool T hE hI hW1 hL) L r r' P :=
  (ceqReg_pool_iff hE hI hW1 hL).2
    ⟨((ceqReg_poolR_iff hE hI hW1 hL).1 h).1, ((ceqReg_poolR_iff hE hI hW1 hL).1 h).2.1,
      ((ceqReg_poolR_iff hE hI hW1 hL).1 h).2.2.poolEqAt⟩

/-- **What the laws ask of pools, on runs.**  The equality of pools on runs satisfies the laws if and
only if, for each instance of a law whose two sides are valid, the pools of the two sides show the
same and are stuck at the same states, at each part of the precondition.  While `CLaw` has the
law `acquire-acquire`, the right side asks it too, and it fails on runs (refinement.md 4.3,
`Pool.not_showsStuckS_acquire_acquire`): the statement is for the calculus without that law. -/
theorem sat_poolR_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
        PoolEqAtR r r' P :=
  proof_sat_poolR_iff hE hI hW1 hL

end Laws

end Ref

end SSA.Designated
