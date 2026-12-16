module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRGoals.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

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

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **The laws on runs, from the goals.**  For each instance of a law that is not one of
`acquire-acquire` and whose two sides are valid, the pools of the two sides are equal on runs, if
the goals for the laws of threads and locks hold and the laws that are not laws of threads hold on
runs. -/
theorem poolEqAtR_ofLaws {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsR T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid Es) true L s s' P₁) (hna : ¬ IsAcquireAcquire s s')
    (hv : CValidReg L s P₁) (hv' : CValidReg L s' P₁) : PoolEqAtR s s' P₁ :=
  proof_poolEqAtR_ofLaws hThr hIn hl hna hv hv'

end Ref

end SSA.Designated
