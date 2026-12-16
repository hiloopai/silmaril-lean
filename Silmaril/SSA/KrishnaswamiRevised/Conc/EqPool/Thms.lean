module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPool.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPool.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeRev T)

/-- An equation holds of the equality of pools if and only if both sides are valid and their pools
show the same. -/
theorem ceqReg_ofPool_iffRev {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} :
    CEqRegRev (EqSemRev.ofPool T hE hI hW1 hL hdag) L r r' P ↔
      CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P :=
  proof_ceqReg_ofPool_iffRev hE hI hW1 hL hdag

/-- **What the laws ask of pools.**  The equality of pools satisfies the laws if and only if, for
each instance of a law whose two sides are valid, the pools of the two sides show the same at
each part of the precondition. -/
theorem sat_ofPool_iffRev {Es : EffSem I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {b : Bool} :
    (EqSemRev.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
        CLawRev 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegRev L r P → CValidRegRev L r' P →
        PoolEqAt r r' P :=
  proof_sat_ofPool_iffRev hE hI hW1 hL hdag

end Laws

end Ref

end SSA
